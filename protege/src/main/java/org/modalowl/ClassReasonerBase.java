package org.modalowl;

import java.util.*;
import org.semanticweb.owlapi.util.Version;
import org.semanticweb.owlapi.model.*;
import org.semanticweb.owlapi.reasoner.*;
import org.semanticweb.owlapi.reasoner.impl.*;
import org.semanticweb.owlapi.util.OWLObjectVisitorAdapter;
import org.semanticweb.owlapi.util.OWLObjectWalker;

/** Shared OWLAPI snapshot, change handling and hierarchy access. */
abstract class ClassReasonerBase extends OWLReasonerBase {
    Hierarchy cached;
    List<OWLClass> names;
    Set<OWLNamedIndividual> individuals;
    Set<OWLEntity> signature;
    private Set<OWLLiteral> literals;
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
    abstract PropertyHierarchy<OWLObjectPropertyExpression> objects(OWLObjectPropertyExpression p);

    private void invalidate() {
        clearEngine();
        cached = null;
        names = null;
        individuals = null;
        signature = null;
        literals = null;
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

    abstract void precompute(List<InferenceType> wanted);

    public final synchronized void precomputeInferences(InferenceType... requests) {
        try { precompute(Arrays.asList(requests)); }
        catch (ProfileViolation error) {
            // Protégé 5.6 installs a failed reasoner and calls isConsistent
            // again before reporting the exception. That second failure hides
            // the profile diagnostic behind a generic reasoner-crash dialog.
            if (!(getReasonerConfiguration() instanceof ReasonerInfo.DesktopConfiguration)) throw error;
            ((ReasonerInfo.DesktopConfiguration)getReasonerConfiguration()).report(error);
            throw new ReasonerInterruptedException(error);
        }
    }

    public Node<OWLClass> getEquivalentClasses(OWLClassExpression c) { return hierarchy(c).equivalents(c); }
    public NodeSet<OWLClass> getSubClasses(OWLClassExpression c, boolean direct) { return hierarchy(c).relatives(c,true,direct); }
    public NodeSet<OWLClass> getSuperClasses(OWLClassExpression c, boolean direct) { return hierarchy(c).relatives(c,false,direct); }
    public Node<OWLClass> getTopClassNode() { return getEquivalentClasses(getOWLDataFactory().getOWLThing()); }
    public Node<OWLClass> getBottomClassNode() { return getEquivalentClasses(getOWLDataFactory().getOWLNothing()); }
    public Node<OWLClass> getUnsatisfiableClasses() { return getBottomClassNode(); }

    // Protégé asks about every property in the signature when refreshing the
    // inferred tree and the Individuals tab, even those hidden by view filters.
    // The modal marker has no browsable relationships or assertion values.
    public Node<OWLObjectPropertyExpression> getTopObjectPropertyNode() {
        return getEquivalentObjectProperties(getOWLDataFactory().getOWLTopObjectProperty());
    }
    public Node<OWLObjectPropertyExpression> getBottomObjectPropertyNode() {
        return getEquivalentObjectProperties(getOWLDataFactory().getOWLBottomObjectProperty());
    }
    public synchronized NodeSet<OWLObjectPropertyExpression> getSubObjectProperties(OWLObjectPropertyExpression p, boolean direct) {
        if (Compiler.modal(p.getNamedProperty())) return new OWLObjectPropertyNodeSet();
        return new OWLObjectPropertyNodeSet(objects(p).relatives(p,true,direct));
    }
    public synchronized NodeSet<OWLObjectPropertyExpression> getSuperObjectProperties(OWLObjectPropertyExpression p, boolean direct) {
        if (Compiler.modal(p.getNamedProperty())) return new OWLObjectPropertyNodeSet();
        return new OWLObjectPropertyNodeSet(objects(p).relatives(p,false,direct));
    }
    public synchronized Node<OWLObjectPropertyExpression> getEquivalentObjectProperties(OWLObjectPropertyExpression p) {
        if (Compiler.modal(p.getNamedProperty())) return new OWLObjectPropertyNode();
        return objects(p).equivalents(p);
    }

    final Set<OWLLiteral> literals() {
        if (literals == null) {
            literals = new HashSet<>();
            new OWLObjectWalker<>(new ArrayList<>(source)).walkStructure(new OWLObjectVisitorAdapter() {
                @Override public void visit(OWLLiteral value) { literals.add(value); }
            });
        }
        return literals;
    }

    private UnsupportedOperationException unsupported() {
        return new UnsupportedOperationException("This inference service is unavailable in Modal EL.");
    }
    public NodeSet<OWLClass> getDisjointClasses(OWLClassExpression entity) { throw unsupported(); }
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
    public NodeSet<OWLNamedIndividual> getDifferentIndividuals(OWLNamedIndividual entity) { throw unsupported(); }
}
