package org.modalowl;

import java.awt.EventQueue;
import java.awt.GraphicsEnvironment;
import org.protege.editor.core.ProtegeManager;
import org.protege.editor.owl.OWLEditorKit;
import org.protege.editor.owl.model.OWLModelManager;
import org.protege.editor.owl.model.UIReasonerExceptionHandler;
import org.protege.editor.owl.model.inference.AbstractProtegeOWLReasonerInfo;
import org.semanticweb.owlapi.model.OWLOntology;
import org.semanticweb.owlapi.reasoner.*;

/** Protégé registration of the DL/S5 engine. */
public class ReasonerInfo extends AbstractProtegeOWLReasonerInfo {
    static final String NAME = "Modal DL";

    public BufferingMode getRecommendedBuffering() { return BufferingMode.BUFFERING; }
    public OWLReasonerFactory getReasonerFactory() { return ModalOWL.dlReasonerFactory(); }

    @Override public OWLReasonerConfiguration getConfiguration(ReasonerProgressMonitor monitor) {
        if (getOWLModelManager() == null || GraphicsEnvironment.isHeadless()) return super.getConfiguration(monitor);
        return new DesktopConfiguration(monitor,getOWLModelManager());
    }

    static final class DesktopConfiguration extends SimpleConfiguration {
        private final transient OWLModelManager model;

        DesktopConfiguration(ReasonerProgressMonitor monitor, OWLModelManager model) {
            super(monitor);
            this.model = model;
        }

        void report(ProfileViolation error) {
            EventQueue.invokeLater(() -> {
                // The initiating window may already have closed.
                for (var kit : ProtegeManager.getInstance().getEditorKitManager().getEditorKits()) {
                    if (kit instanceof OWLEditorKit && kit.getModelManager() == model) {
                        new UIReasonerExceptionHandler(((OWLEditorKit)kit).getOWLWorkspace()).handle(error);
                        return;
                    }
                }
            });
        }
    }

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
