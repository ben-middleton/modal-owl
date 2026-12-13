package org.modalowl;

import java.io.*;
import java.util.*;
import java.util.function.Function;
import org.semanticweb.owlapi.model.*;
import org.semanticweb.owlapi.reasoner.*;

/** OWL 2 EL with pointed S4 possibility, evaluated by the bundled Rust classifier. */
final class ElReasoner extends ClassReasonerBase {
    private final NativeEngine engine = new NativeEngine();
    private ElActualTypes actual;
    private ElCompiler compiled;

    ElReasoner(OWLOntology o, OWLReasonerConfiguration config, BufferingMode mode) { super(o,config,mode); }
    public String getReasonerName() { return ElReasonerInfo.NAME; }
    public void interrupt() { engine.interrupt(); }

    @Override void clearEngine() {
        actual = null;
        compiled = null;
    }

    private ElCompiler prepare(Collection<OWLClassExpression> extra) {
        engine.begin();
        checkSignature(extra);
        if (compiled != null && extra.stream().allMatch(compiled::contains)) return compiled;
        Set<OWLClassExpression> terms = new LinkedHashSet<>(names);
        terms.addAll(extra);
        ElCompiler result = new ElCompiler(source,terms);
        // Fresh terms can introduce additional rigid individuals. Keep them
        // scoped to this request instead of growing the base ontology.
        if (terms.size() == names.size()) compiled = result;
        return result;
    }

    synchronized Hierarchy hierarchy(OWLClassExpression term) {
        if (cached == null || !cached.contains(term)) {
            ElCompiler c = prepare(Collections.singleton(term));
            List<OWLClassExpression> terms = new ArrayList<>(names);
            if (!terms.contains(term)) terms.add(term);
            int[] ids = terms.stream().mapToInt(c::expr).toArray();
            StringBuilder request = new StringBuilder(c.program).append("classify");
            for (int id : ids) request.append(' ').append(id);
            request.append('\n');
            ReasonerProgressMonitor monitor = monitor();
            monitor.reasonerTaskStarted("Classifying " + getReasonerName());
            try {
                cached = engine.evaluate(request.toString(),getTimeOut(),
                    input -> new Hierarchy(terms,names,ids,input));
                consistent = !cached.le(getOWLDataFactory().getOWLThing(),getOWLDataFactory().getOWLNothing());
            } finally { monitor.reasonerTaskStopped(); }
        }
        if (!consistent) throw new InconsistentOntologyException();
        return cached;
    }

    private static boolean answer(BufferedReader reader) throws IOException {
        String line = reader.readLine();
        if ("true".equals(line)) return true;
        if ("false".equals(line)) return false;
        throw new ReasonerInternalException("Invalid native answer: " + line);
    }

    private <T> T checked(ElCompiler c, String queries, NativeEngine.ResultReader<T> read) {
        return engine.evaluate(c.program + "consistent\n" + queries,getTimeOut(),reader -> {
            consistent = answer(reader);
            if (!consistent) throw new InconsistentOntologyException();
            return read.read(reader);
        });
    }

    // A class assertion must never be answered from the necessary hierarchy,
    // even when the singleton and class both occur in the cached signature.
    private synchronized boolean test(Collection<? extends OWLAxiom> axioms) {
        Set<OWLClassExpression> extra = new LinkedHashSet<>();
        List<Function<ElCompiler,String>> pending = new ArrayList<>();
        BitSet expectFalse = new BitSet();
        OWLDataFactory df = getOWLDataFactory();
        for (OWLAxiom axiom : axioms) {
            if (axiom instanceof OWLPropertyAssertionAxiom) {
                OWLPropertyAssertionAxiom<?,?> fact = (OWLPropertyAssertionAxiom<?,?>)axiom;
                OWLClassExpression value = ElCompiler.value(df,fact);
                if (ElCompiler.negative(fact)) {
                    // An absent edge is entailed only if adding it here is impossible.
                    OWLClassExpression edge = df.getOWLObjectIntersectionOf(df.getOWLObjectOneOf(fact.getSubject()),value);
                    extra.add(edge);
                    expectFalse.set(pending.size());
                    pending.add(c -> "satisfiable " + c.expr(edge));
                    continue;
                }
                axiom = df.getOWLClassAssertionAxiom(value,fact.getSubject());
            }
            if (axiom instanceof OWLClassAssertionAxiom) {
                OWLClassAssertionAxiom fact = (OWLClassAssertionAxiom)axiom;
                OWLIndividual a = fact.getIndividual();
                OWLClassExpression type = fact.getClassExpression();
                if (actual != null && a.isNamed() && individuals.contains(a.asOWLNamedIndividual()) && actual.knows(type)) {
                    if (!actual.includes(a.asOWLNamedIndividual(),type)) return false;
                    continue;
                }
                extra.add(getOWLDataFactory().getOWLObjectOneOf(a));
                extra.add(type);
                pending.add(c -> "instance " + c.nominal(a) + " " + c.expr(type));
            } else if (axiom instanceof OWLSubClassOfAxiom) {
                OWLSubClassOfAxiom sub = (OWLSubClassOfAxiom)axiom;
                OWLClassExpression a = sub.getSubClass(), b = sub.getSuperClass();
                if (cached != null && cached.contains(a) && cached.contains(b)) {
                    if (!consistent) throw new InconsistentOntologyException();
                    if (!cached.le(a,b)) return false;
                    continue;
                }
                extra.add(a);
                extra.add(b);
                pending.add(c -> "query " + c.expr(a) + " " + c.expr(b));
            } else throw new UnsupportedEntailmentTypeException(axiom);
        }
        if (pending.isEmpty()) return true;
        ElCompiler c = prepare(extra);
        StringBuilder questions = new StringBuilder();
        for (Function<ElCompiler,String> q : pending) questions.append(q.apply(c)).append('\n');
        return checked(c,questions.toString(),reader -> {
            boolean result = true;
            for (int i = 0; i < pending.size(); i++) result &= answer(reader) != expectFalse.get(i);
            return result;
        });
    }

    public synchronized boolean isConsistent() {
        if (consistent == null) {
            ElCompiler c = prepare(Collections.emptySet());
            consistent = engine.evaluate(c.program + "consistent\n",getTimeOut(),ElReasoner::answer);
        }
        return consistent;
    }

    public synchronized boolean isSatisfiable(OWLClassExpression term) {
        ElCompiler c = prepare(Collections.singleton(term));
        return checked(c,"satisfiable " + c.expr(term) + "\n",ElReasoner::answer);
    }

    // Fresh individuals and expressions are scoped to the request. Reuse the
    // rows for the ontology's own signature until the reasoner is flushed.
    private ElActualTypes types(OWLClassExpression term, OWLNamedIndividual subject) {
        loadSignature();
        boolean fresh = subject != null && !individuals.contains(subject);
        if (!fresh && actual != null && actual.knows(term)) return actual;
        Set<OWLNamedIndividual> subjects = fresh ? new LinkedHashSet<>(individuals) : individuals;
        Set<OWLClassExpression> extra = new LinkedHashSet<>();
        extra.add(term);
        if (fresh) {
            subjects.add(subject);
            extra.add(getOWLDataFactory().getOWLObjectOneOf(subject));
        }
        ElCompiler c = prepare(extra);
        StringBuilder request = new StringBuilder();
        for (OWLNamedIndividual a : subjects) request.append("types ").append(c.nominal(a)).append('\n');
        ElActualTypes result = checked(c,request.toString(),in -> new ElActualTypes(c,subjects,names,in));
        if (c == compiled) actual = result;
        return result;
    }

    public synchronized NodeSet<OWLClass> getTypes(OWLNamedIndividual a, boolean direct) {
        OWLClass top = getOWLDataFactory().getOWLThing();
        ElActualTypes assertions = types(top,a);
        return hierarchy(top).types(assertions.types(a),direct);
    }

    public synchronized NodeSet<OWLNamedIndividual> getInstances(OWLClassExpression term, boolean direct) {
        ElActualTypes assertions = types(term,null);
        Set<OWLClass> stricter = direct ? getSubClasses(term,false).getFlattened() : Collections.emptySet();
        return assertions.instances(term,stricter,getIndividualNodeSetPolicy());
    }

    public synchronized Node<OWLNamedIndividual> getSameIndividuals(OWLNamedIndividual a) {
        return types(getOWLDataFactory().getOWLThing(),a).same(a);
    }
    public synchronized void precomputeInferences(InferenceType... requests) {
        List<InferenceType> wanted = Arrays.asList(requests);
        OWLClass top = getOWLDataFactory().getOWLThing();
        if (wanted.contains(InferenceType.CLASS_HIERARCHY)) hierarchy(top);
        if (wanted.contains(InferenceType.CLASS_ASSERTIONS)) types(top,null);
    }
    public synchronized boolean isPrecomputed(InferenceType t) {
        return t == InferenceType.CLASS_HIERARCHY && cached != null
            || t == InferenceType.CLASS_ASSERTIONS && actual != null;
    }
    public boolean isEntailmentCheckingSupported(AxiomType<?> t) {
        return t.equals(AxiomType.SUBCLASS_OF) || t.equals(AxiomType.CLASS_ASSERTION)
            || t.equals(AxiomType.OBJECT_PROPERTY_ASSERTION) || t.equals(AxiomType.DATA_PROPERTY_ASSERTION)
            || t.equals(AxiomType.NEGATIVE_OBJECT_PROPERTY_ASSERTION) || t.equals(AxiomType.NEGATIVE_DATA_PROPERTY_ASSERTION);
    }
    public boolean isEntailed(OWLAxiom a) { return test(Collections.singleton(a)); }
    public boolean isEntailed(Set<? extends OWLAxiom> axioms) { return axioms.isEmpty() || test(axioms); }
}
