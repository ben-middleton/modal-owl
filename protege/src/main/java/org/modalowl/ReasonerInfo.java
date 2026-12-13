package org.modalowl;

import org.protege.editor.owl.model.inference.AbstractProtegeOWLReasonerInfo;
import org.semanticweb.owlapi.model.OWLOntology;
import org.semanticweb.owlapi.reasoner.*;

/** Protégé registration of the DL/S5 engine. */
public class ReasonerInfo extends AbstractProtegeOWLReasonerInfo {
    static final String NAME = "Modal DL";

    public BufferingMode getRecommendedBuffering() { return BufferingMode.BUFFERING; }
    public OWLReasonerFactory getReasonerFactory() { return ModalOWL.dlReasonerFactory(); }

    public static class Factory implements OWLReasonerFactory {
        public String getReasonerName() { return NAME; }
        public OWLReasoner createReasoner(OWLOntology o) { return createReasoner(o,new SimpleConfiguration()); }
        public OWLReasoner createNonBufferingReasoner(OWLOntology o) { return createNonBufferingReasoner(o,new SimpleConfiguration()); }
        public OWLReasoner createReasoner(OWLOntology o, OWLReasonerConfiguration c) {
            return create(o,c,BufferingMode.BUFFERING);
        }
        public OWLReasoner createNonBufferingReasoner(OWLOntology o, OWLReasonerConfiguration c) {
            return create(o,c,BufferingMode.NON_BUFFERING);
        }
        ClassReasonerBase create(OWLOntology o, OWLReasonerConfiguration c, BufferingMode mode) {
            return new ModalReasoner(o,c,mode);
        }
    }
}
