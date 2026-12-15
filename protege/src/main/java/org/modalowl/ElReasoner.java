package org.modalowl;

import java.io.*;
import java.util.*;
import java.util.function.Function;
import org.semanticweb.owlapi.model.*;
import org.semanticweb.owlapi.reasoner.*;
import org.semanticweb.owlapi.reasoner.impl.*;

/** OWL 2 EL with pointed S4 possibility, evaluated by the bundled Rust classifier. */
final class ElReasoner extends ClassReasonerBase {
    private final NativeEngine engine = new NativeEngine();
    private ElActualTypes actual;
    private ElCompiler compiled;
    private PropertyHierarchy<OWLObjectPropertyExpression> objects;
    private Values values;

    ElReasoner(OWLOntology o, OWLReasonerConfiguration config, BufferingMode mode) { super(o,config,mode); }
    public String getReasonerName() { return ElReasonerInfo.NAME; }
    public void interrupt() { engine.interrupt(); }

    @Override void clearEngine() {
        actual = null;
        compiled = null;
        objects = null;
        values = null;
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

    private Hierarchy classify(ElCompiler c, List<OWLClassExpression> terms, List<OWLClass> classes) {
        int[] ids = terms.stream().mapToInt(c::expr).toArray();
        StringBuilder request = new StringBuilder(c.program).append("classify");
        for (int id : ids) request.append(' ').append(id);
        request.append('\n');
        return engine.evaluate(request.toString(),getTimeOut(),input -> new Hierarchy(terms,classes,ids,input));
    }

    synchronized Hierarchy hierarchy(OWLClassExpression term) {
        if (cached == null || !cached.contains(term)) {
            ElCompiler c = prepare(Collections.singleton(term));
            List<OWLClassExpression> terms = new ArrayList<>(names);
            if (!terms.contains(term)) terms.add(term);
            ReasonerProgressMonitor monitor = monitor();
            monitor.reasonerTaskStarted("Classifying " + getReasonerName());
            try {
                cached = classify(c,terms,names);
                consistent = !cached.le(getOWLDataFactory().getOWLThing(),getOWLDataFactory().getOWLNothing());
            } finally { monitor.reasonerTaskStopped(); }
        }
        if (!consistent) throw new InconsistentOntologyException();
        return cached;
    }

    private void checkProperty(OWLEntity p) {
        if (!isConsistent()) throw new InconsistentOntologyException();
        if (getFreshEntityPolicy() == FreshEntityPolicy.DISALLOW && !p.isBuiltIn() && !signature.contains(p))
            throw new FreshEntitiesException(p);
    }

    // r is included in s iff (r some X) is necessarily included in (s some X)
    // for a fresh X. A countermodel can interpret X as the one missing edge's
    // endpoint. Classify all named roles together, outside the class cache.
    @Override PropertyHierarchy<OWLObjectPropertyExpression> objects(OWLObjectPropertyExpression p) {
        if (p.isAnonymous()) throw new UnsupportedOperationException("Modal EL requires named object properties.");
        checkProperty(p.asOWLObjectProperty());
        boolean fresh = !p.isOWLTopObjectProperty() && !p.isOWLBottomObjectProperty() && !signature.contains(p);
        if (!fresh && objects != null) return objects;
        engine.begin();
        OWLDataFactory df = getOWLDataFactory();
        Set<OWLObjectPropertyExpression> roles = new TreeSet<>();
        roles.add(df.getOWLTopObjectProperty());
        roles.add(df.getOWLBottomObjectProperty());
        for (OWLEntity e : signature)
            if (e.isOWLObjectProperty() && !Compiler.modal(e.asOWLObjectProperty())) roles.add(e.asOWLObjectProperty());
        OWLClass x = df.getOWLClass(IRI.create("urn:modalowl:probe:" + UUID.randomUUID()));
        Map<OWLObjectPropertyExpression,OWLClassExpression> probes = new LinkedHashMap<>();
        for (OWLObjectPropertyExpression role : roles) probes.put(role,df.getOWLObjectSomeValuesFrom(role,x));
        if (fresh) probes.put(p,df.getOWLObjectSomeValuesFrom(p,x));
        List<OWLClassExpression> terms = new ArrayList<>(probes.values());
        Hierarchy h = classify(new ElCompiler(source,terms),terms,Collections.emptyList());
        PropertyHierarchy<OWLObjectPropertyExpression> result = new PropertyHierarchy<>(roles,
            (r,s) -> h.le(probes.get(r),probes.get(s)),OWLObjectPropertyNode::new);
        if (!fresh) objects = result;
        return result;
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

    // Protégé asks about every property when an individual is selected.
    // One actual-world saturation supplies all its named and literal values.
    private static final class Values {
        final OWLNamedIndividual subject;
        final ElCompiler compiler;
        final Map<Integer,Set<Integer>> objects = new HashMap<>(), data = new HashMap<>();

        Values(OWLNamedIndividual subject, ElCompiler compiler, BufferedReader input) throws IOException {
            this.subject = subject;
            this.compiler = compiler;
            String line = input.readLine();
            if (line == null) throw new ReasonerInternalException("Missing native property values");
            StringTokenizer tokens = new StringTokenizer(line);
            while (tokens.hasMoreTokens()) {
                String kind = tokens.nextToken();
                if (!kind.equals("o") && !kind.equals("d"))
                    throw new ReasonerInternalException("Unexpected property kind: " + kind);
                int role = Integer.parseInt(tokens.nextToken()), value = Integer.parseInt(tokens.nextToken());
                (kind.equals("o") ? objects : data).computeIfAbsent(role,k -> new HashSet<>()).add(value);
            }
        }
    }

    private Values values(OWLNamedIndividual a) {
        if (values != null && values.subject.equals(a)) return values;
        ElCompiler c = prepare(List.of(getOWLDataFactory().getOWLObjectOneOf(a)));
        values = checked(c,"values " + c.nominal(a) + "\n",input -> new Values(a,c,input));
        return values;
    }

    public synchronized NodeSet<OWLNamedIndividual> getObjectPropertyValues(OWLNamedIndividual a, OWLObjectPropertyExpression p) {
        OWLNamedIndividualNodeSet result = new OWLNamedIndividualNodeSet();
        if (Compiler.modal(p.getNamedProperty())) return result;
        checkProperty(p.getNamedProperty());
        OWLDataFactory df = getOWLDataFactory();
        if (p.isAnonymous()) return getInstances(df.getOWLObjectHasValue(p.getNamedProperty(),a),false);
        Values row = values(a);
        Set<Integer> targets = row.objects.getOrDefault(row.compiler.objectId(p),Collections.emptySet());
        if (!targets.isEmpty() || p.isOWLTopObjectProperty()) for (OWLNamedIndividual b : individuals) {
            if (p.isOWLTopObjectProperty() || targets.contains(row.compiler.nominal(b)))
                result.addNode(getIndividualNodeSetPolicy() == IndividualNodeSetPolicy.BY_SAME_AS
                    ? getSameIndividuals(b) : new OWLNamedIndividualNode(b));
        }
        return result;
    }

    public synchronized Set<OWLLiteral> getDataPropertyValues(OWLNamedIndividual a, OWLDataProperty p) {
        checkProperty(p);
        if (p.isOWLTopDataProperty()) {
            checkSignature(List.of(getOWLDataFactory().getOWLObjectOneOf(a)));
            return new HashSet<>(literals());
        }
        Values row = values(a);
        Set<Integer> ids = row.data.getOrDefault(row.compiler.dataId(p),Collections.emptySet());
        Set<OWLLiteral> result = new HashSet<>();
        if (!ids.isEmpty()) for (OWLLiteral value : literals())
            if (ids.contains(row.compiler.literal(value))) result.add(value);
        return result;
    }

    @Override void precompute(List<InferenceType> wanted) {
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
