package org.modalowl;

import org.semanticweb.owlapi.model.*;
import org.semanticweb.owlapi.reasoner.OWLReasonerFactory;

/** Public OWLAPI entry points for document formats, modal expressions and reasoning. */
public final class ModalOWL {
    private ModalOWL() {}

    public static void install(OWLOntologyManager manager) { ModalFormats.install(manager); }

    /** The original programmatic entry point continues to select Modal DL. */
    public static OWLReasonerFactory reasonerFactory() { return dlReasonerFactory(); }

    public static OWLReasonerFactory dlReasonerFactory() { return new ReasonerInfo.Factory(); }

    public static OWLReasonerFactory elReasonerFactory() { return new ElReasonerInfo.Factory(); }

    public static OWLClassExpression possible(OWLClassExpression operand) {
        return Compiler.DF.getOWLObjectSomeValuesFrom(Compiler.DF.getOWLObjectProperty(Compiler.MODAL_ROLE),operand);
    }

    public static OWLClassExpression necessary(OWLClassExpression operand) {
        return Compiler.DF.getOWLObjectAllValuesFrom(Compiler.DF.getOWLObjectProperty(Compiler.MODAL_ROLE),operand);
    }

    public static OWLClassExpression parse(OWLOntology ontology, String manchester) {
        return new Expressions(ontology).parse(manchester);
    }
}
