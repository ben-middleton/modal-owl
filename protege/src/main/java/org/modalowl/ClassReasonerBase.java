package org.modalowl;

import java.util.*;
import org.semanticweb.owlapi.util.Version;
import org.semanticweb.owlapi.model.*;
import org.semanticweb.owlapi.reasoner.*;
import org.semanticweb.owlapi.reasoner.impl.OWLReasonerBase;

/** Shared OWLAPI snapshot, change handling and hierarchy access. The EL
 * engine provides class and instance services. DL adds property services. */
abstract class ClassReasonerBase extends OWLReasonerBase {
    Hierarchy cached;
    List<OWLClass> names;
    Set<OWLNamedIndividual> individuals;
    Set<OWLEntity> signature;
    Boolean consistent;
    Collection<OWLAxiom> source;

    ClassReasonerBase(OWLOntology o, OWLReasonerConfiguration config, BufferingMode mode) {
        super(o,config,mode);
        source = AnonymousAssertions.separate(o,getReasonerAxioms());
    }

    public Version getReasonerVersion() { return new Version(1,1,0,0); }
    public void dispose() { interrupt(); synchronized (this) { invalidate(); super.dispose(); } }

    abstract void clearEngine();
    abstract Hierarchy hierarchy(OWLClassExpression term);

    private void invalidate() {
        clearEngine();
        cached = null;
        names = null;
        individuals = null;
        signature = null;
        consistent = null;
    }
    public synchronized void flush() {
        super.flush();
        invalidate();
        source = AnonymousAssertions.separate(getRootOntology(),getReasonerAxioms());
    }
    protected synchronized void handleChanges(Set<OWLAxiom> added, Set<OWLAxiom> removed) { invalidate(); }

    final void loadSignature() {
        if (names == null) {
            for (OWLOntology ontology : getRootOntology().getImportsClosure()) {
                for (OWLImportsDeclaration declaration : ontology.getImportsDeclarations())
                    if (ontology.getOWLOntologyManager().getImportedOntology(declaration) == null)
                        throw new ReasonerInternalException("Unresolved import " + declaration.getIRI());
            }
            Set<OWLClass> classes = new TreeSet<>();
            individuals = new TreeSet<>();
            signature = new HashSet<>();
            for (OWLAxiom axiom : source) {
                classes.addAll(axiom.getClassesInSignature());
                individuals.addAll(axiom.getIndividualsInSignature());
                signature.addAll(axiom.getSignature());
            }
            classes.add(getOWLDataFactory().getOWLThing());
            classes.add(getOWLDataFactory().getOWLNothing());
            names = new ArrayList<>(classes);
        }
    }

    final void checkSignature(Collection<OWLClassExpression> extra) {
        loadSignature();
        if (getFreshEntityPolicy() == FreshEntityPolicy.DISALLOW) for (OWLClassExpression q : extra) {
            for (OWLEntity e : q.getSignature())
                if (!e.isBuiltIn() && !e.getIRI().equals(Compiler.MODAL_ROLE) && !signature.contains(e))
                    throw new FreshEntitiesException(e);
        }
    }

    final ReasonerProgressMonitor monitor() { return getReasonerConfiguration().getProgressMonitor(); }

    public Set<InferenceType> getPrecomputableInferenceTypes() {
        return EnumSet.of(InferenceType.CLASS_HIERARCHY,InferenceType.CLASS_ASSERTIONS);
    }

    public Node<OWLClass> getEquivalentClasses(OWLClassExpression c) { return hierarchy(c).equivalents(c); }
    public NodeSet<OWLClass> getSubClasses(OWLClassExpression c, boolean direct) { return hierarchy(c).relatives(c,true,direct); }
    public NodeSet<OWLClass> getSuperClasses(OWLClassExpression c, boolean direct) { return hierarchy(c).relatives(c,false,direct); }
    public Node<OWLClass> getTopClassNode() { return getEquivalentClasses(getOWLDataFactory().getOWLThing()); }
    public Node<OWLClass> getBottomClassNode() { return getEquivalentClasses(getOWLDataFactory().getOWLNothing()); }
    public Node<OWLClass> getUnsatisfiableClasses() { return getBottomClassNode(); }

    private UnsupportedOperationException unsupported() {
        return new UnsupportedOperationException("Modal EL provides class reasoning and actual instance queries");
    }
    public NodeSet<OWLClass> getDisjointClasses(OWLClassExpression entity) { throw unsupported(); }
    public Node<OWLObjectPropertyExpression> getTopObjectPropertyNode() { throw unsupported(); }
    public Node<OWLObjectPropertyExpression> getBottomObjectPropertyNode() { throw unsupported(); }
    public NodeSet<OWLObjectPropertyExpression> getSubObjectProperties(OWLObjectPropertyExpression entity, boolean argument) { throw unsupported(); }
    public NodeSet<OWLObjectPropertyExpression> getSuperObjectProperties(OWLObjectPropertyExpression entity, boolean argument) { throw unsupported(); }
    public Node<OWLObjectPropertyExpression> getEquivalentObjectProperties(OWLObjectPropertyExpression entity) { throw unsupported(); }
    public NodeSet<OWLObjectPropertyExpression> getDisjointObjectProperties(OWLObjectPropertyExpression entity) { throw unsupported(); }
    public Node<OWLObjectPropertyExpression> getInverseObjectProperties(OWLObjectPropertyExpression entity) { throw unsupported(); }
    public NodeSet<OWLClass> getObjectPropertyDomains(OWLObjectPropertyExpression entity, boolean argument) { throw unsupported(); }
    public NodeSet<OWLClass> getObjectPropertyRanges(OWLObjectPropertyExpression entity, boolean argument) { throw unsupported(); }
    public Node<OWLDataProperty> getTopDataPropertyNode() { throw unsupported(); }
    public Node<OWLDataProperty> getBottomDataPropertyNode() { throw unsupported(); }
    public NodeSet<OWLDataProperty> getSubDataProperties(OWLDataProperty entity, boolean argument) { throw unsupported(); }
    public NodeSet<OWLDataProperty> getSuperDataProperties(OWLDataProperty entity, boolean argument) { throw unsupported(); }
    public Node<OWLDataProperty> getEquivalentDataProperties(OWLDataProperty entity) { throw unsupported(); }
    public NodeSet<OWLDataProperty> getDisjointDataProperties(OWLDataPropertyExpression entity) { throw unsupported(); }
    public NodeSet<OWLClass> getDataPropertyDomains(OWLDataProperty entity, boolean argument) { throw unsupported(); }
    public NodeSet<OWLNamedIndividual> getObjectPropertyValues(OWLNamedIndividual entity, OWLObjectPropertyExpression argument) { throw unsupported(); }
    public Set<OWLLiteral> getDataPropertyValues(OWLNamedIndividual entity, OWLDataProperty argument) { throw unsupported(); }
    public NodeSet<OWLNamedIndividual> getDifferentIndividuals(OWLNamedIndividual entity) { throw unsupported(); }
}
