package org.modalowl;

import java.util.*;
import org.semanticweb.owlapi.model.*;
import org.semanticweb.owlapi.reasoner.*;

final class ModalReasoner extends PropertyReasoner {
    private final LocalDl.Task task = new LocalDl.Task();
    private ActualTypes actual;
    private S5 base, query;

    ModalReasoner(OWLOntology o, OWLReasonerConfiguration config, BufferingMode mode) { super(o,config,mode); }
    public String getReasonerName() { return ReasonerInfo.NAME; }
    public void interrupt() { task.interrupt(); }

    @Override void clearEngine() {
        clearProperties();
        actual = null;
        if (base != null) base.close();
        if (query != null) query.close();
        base = query = null;
    }

    private S5 prepare(OWLClassExpression... extra) {
        task.begin(getTimeOut());
        checkSignature(Arrays.asList(extra));
        if (base == null) {
            base = new S5(new Compiler(source,names),task);
            actual = new ActualTypes(base,individuals,names);
        }
        if (Arrays.stream(extra).allMatch(base.compiler::contains)) return base;
        if (query != null && Arrays.stream(extra).allMatch(query.compiler::contains)
                && individuals.containsAll(query.compiler.names)) return query;
        // Keep fresh names scoped to this request. The set of names affects
        // both rigidity and the interpretation of OWL keys.
        Set<OWLClassExpression> terms = new LinkedHashSet<>(names);
        Collections.addAll(terms,extra);
        if (query != null) { query.close(); query = null; }
        query = new S5(new Compiler(source,terms),task);
        return query;
    }

    private S5 checked(OWLClassExpression... extra) {
        S5 engine = prepare(extra);
        if (consistent == null) consistent = base.consistent();
        if (!consistent) throw new InconsistentOntologyException();
        return engine;
    }

    @Override void checkQuery(OWLObject q) {
        checked();
        for (OWLEntity entity : q.getSignature()) {
            if (entity.getIRI().equals(Compiler.MODAL_ROLE))
                throw new IllegalArgumentException("Use 'possibly' or 'necessarily' in a class expression.");
            if (getFreshEntityPolicy() == FreshEntityPolicy.DISALLOW && !entity.isBuiltIn() && !signature.contains(entity))
                throw new FreshEntitiesException(entity);
        }
    }

    @Override boolean impossible(OWLClassExpression witness, OWLAxiom... definitions) {
        // Fresh probes in these queries are local symbols, never new names.
        List<OWLAxiom> axioms = new ArrayList<>(source);
        Collections.addAll(axioms,definitions);
        OWLClass bottom = getOWLDataFactory().getOWLNothing();
        try (S5 test = new S5(new Compiler(axioms,List.of(witness,bottom)),task)) {
            return test.subclass(witness,bottom);
        }
    }

    synchronized Hierarchy hierarchy(OWLClassExpression term) {
        if (cached != null && cached.contains(term)) return cached;
        S5 engine = checked(term);
        List<OWLClassExpression> terms = new ArrayList<>(names);
        if (!terms.contains(term)) terms.add(term);
        monitor().reasonerTaskStarted("Classifying " + getReasonerName());
        try {
            Hierarchy result = new Hierarchy(terms,names,engine,monitor());
            if (individuals.containsAll(engine.compiler.names)) cached = result;
            return result;
        } finally { monitor().reasonerTaskStopped(); }
    }

    public synchronized boolean isConsistent() {
        if (consistent == null) consistent = prepare().consistent();
        return consistent;
    }

    public synchronized boolean isSatisfiable(OWLClassExpression term) {
        return checked(term).satisfiable(term);
    }

    private ActualTypes types(OWLClassExpression term, OWLNamedIndividual a) {
        loadSignature();
        S5 engine = a == null || individuals.contains(a) ? checked(term)
            : checked(term,getOWLDataFactory().getOWLObjectOneOf(a));
        return engine == base ? actual : new ActualTypes(engine,individuals,names);
    }

    public synchronized NodeSet<OWLClass> getTypes(OWLNamedIndividual a, boolean direct) {
        OWLClass top = getOWLDataFactory().getOWLThing();
        Set<OWLClass> classes = types(top,a).types(a);
        return hierarchy(top).types(classes,direct);
    }

    public synchronized NodeSet<OWLNamedIndividual> getInstances(OWLClassExpression term, boolean direct) {
        Set<OWLClass> stricter = direct ? getSubClasses(term,false).getFlattened() : Collections.emptySet();
        return types(term,null).instances(term,stricter,getIndividualNodeSetPolicy());
    }

    public synchronized Node<OWLNamedIndividual> getSameIndividuals(OWLNamedIndividual a) {
        return types(getOWLDataFactory().getOWLThing(),a).same(a);
    }

    public synchronized void precomputeInferences(InferenceType... requests) {
        List<InferenceType> wanted = Arrays.asList(requests);
        if (wanted.contains(InferenceType.CLASS_HIERARCHY)) hierarchy(getOWLDataFactory().getOWLThing());
        if (wanted.contains(InferenceType.CLASS_ASSERTIONS)) {
            checked();
            monitor().reasonerTaskStarted("Checking actual class assertions");
            try { actual.precompute(monitor()); }
            finally { monitor().reasonerTaskStopped(); }
        }
    }

    public synchronized boolean isPrecomputed(InferenceType t) {
        return t == InferenceType.CLASS_HIERARCHY && cached != null
            || t == InferenceType.CLASS_ASSERTIONS && actual != null && actual.isComplete();
    }

    public boolean isEntailmentCheckingSupported(AxiomType<?> t) {
        return supportsProperty(t) || t.equals(AxiomType.SUBCLASS_OF) || t.equals(AxiomType.DISJOINT_UNION)
            || t.equals(AxiomType.HAS_KEY) || t.equals(AxiomType.DATATYPE_DEFINITION)
            || OWLSubClassOfAxiomShortCut.class.isAssignableFrom(t.getActualClass())
            || OWLSubClassOfAxiomSetShortCut.class.isAssignableFrom(t.getActualClass());
    }

    public synchronized boolean isEntailed(OWLAxiom a) {
        a = a.getAxiomWithoutAnnotations();
        if (!a.getAnonymousIndividuals().isEmpty()) return isEntailed(Collections.singleton(a));
        if (a instanceof OWLClassAssertionAxiom || a instanceof OWLPropertyAssertionAxiom) {
            OWLSubClassOfAxiom sub = ((OWLSubClassOfAxiomShortCut)a).asOWLSubClassOfAxiom();
            OWLNamedIndividual subject = (a instanceof OWLClassAssertionAxiom
                ? ((OWLClassAssertionAxiom)a).getIndividual() : ((OWLPropertyAssertionAxiom<?,?>)a).getSubject())
                .asOWLNamedIndividual();
            OWLClassExpression term = sub.getSuperClass();
            return types(term,subject).includes(subject,term);
        }
        if (a instanceof OWLSubClassOfAxiom) {
            OWLSubClassOfAxiom sub = (OWLSubClassOfAxiom)a;
            OWLClassExpression left = sub.getSubClass(), right = sub.getSuperClass();
            if (cached != null && cached.contains(left) && cached.contains(right)) return cached.le(left,right);
            return checked(left,right).subclass(left,right);
        }
        if (a instanceof OWLDisjointUnionAxiom) {
            OWLDisjointUnionAxiom union = (OWLDisjointUnionAxiom)a;
            return isEntailed(union.getOWLEquivalentClassesAxiom()) && isEntailed(union.getOWLDisjointClassesAxiom());
        }
        if (a instanceof OWLHasKeyAxiom) {
            OWLHasKeyAxiom key = (OWLHasKeyAxiom)a;
            for (OWLPropertyExpression p : key.getPropertyExpressions()) {
                checkQuery(p);
                if (p.isOWLTopDataProperty())
                    throw ProfileViolation.invalid(a,"owl:topDataProperty is allowed only as a superproperty.");
            }
            return checked(key.getClassExpression()).key(key);
        }
        if (a instanceof OWLDatatypeDefinitionAxiom) {
            checkQuery(a);
            OWLDataFactory df = getOWLDataFactory();
            OWLDatatypeDefinitionAxiom def = (OWLDatatypeDefinitionAxiom)a;
            OWLDataRange d = def.getDatatype(), range = def.getDataRange();
            OWLDataRange difference = df.getOWLDataUnionOf(
                df.getOWLDataIntersectionOf(d,df.getOWLDataComplementOf(range)),
                df.getOWLDataIntersectionOf(range,df.getOWLDataComplementOf(d)));
            OWLDataProperty probe = df.getOWLDataProperty(IRI.create("urn:modalowl:probe:" + UUID.randomUUID()));
            return impossible(df.getOWLDataSomeValuesFrom(probe,difference));
        }
        if (a instanceof OWLReflexiveObjectPropertyAxiom) return propertyEntailed(a);
        if (a instanceof OWLSubClassOfAxiomShortCut)
            return isEntailed(((OWLSubClassOfAxiomShortCut)a).asOWLSubClassOfAxiom());
        if (a instanceof OWLSubClassOfAxiomSetShortCut)
            return isEntailed(((OWLSubClassOfAxiomSetShortCut)a).asOWLSubClassOfAxioms());
        if (supportsProperty(a.getAxiomType())) return propertyEntailed(a);
        throw new UnsupportedEntailmentTypeException(a);
    }

    public synchronized boolean isEntailed(Set<? extends OWLAxiom> axioms) {
        Set<OWLAxiom> anonymous = new LinkedHashSet<>();
        for (OWLAxiom a : axioms) {
            OWLAxiom bare = a.getAxiomWithoutAnnotations();
            if (!bare.getAnonymousIndividuals().isEmpty()) anonymous.add(bare);
            else if (!isEntailed(bare)) return false;
        }
        for (OWLClassExpression c : AnonymousAssertions.rollUp(anonymous)) {
            OWLClassExpression exists = getOWLDataFactory().getOWLObjectSomeValuesFrom(
                getOWLDataFactory().getOWLTopObjectProperty(),c);
            if (isSatisfiable(Compiler.not(exists))) return false;
        }
        return true;
    }
}
