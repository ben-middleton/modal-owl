package org.modalowl;

import org.semanticweb.owlapi.model.OWLOntology;
import org.semanticweb.owlapi.reasoner.*;

/** Protégé registration of the EL/S4 engine. */
public final class ElReasonerInfo extends ReasonerInfo {
    static final String NAME = "Modal EL";

    @Override public OWLReasonerFactory getReasonerFactory() { return ModalOWL.elReasonerFactory(); }

    public static final class Factory extends ReasonerInfo.Factory {
        @Override public String getReasonerName() { return NAME; }
        @Override ClassReasonerBase create(OWLOntology o, OWLReasonerConfiguration c, BufferingMode mode) {
            return new ElReasoner(o,c,mode);
        }
    }
}
