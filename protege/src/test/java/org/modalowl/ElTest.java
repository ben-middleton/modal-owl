package org.modalowl;

import java.io.File;
import java.util.*;
import org.semanticweb.owlapi.model.*;
import org.semanticweb.owlapi.reasoner.*;
import static org.modalowl.IntegrationTest.*;

/** Distinguish the two inference relations on exactly the same input. */
final class ElTest {
    static void run() throws Exception {
        OWLOntologyManager m = manager();
        OWLOntology o = m.loadOntologyFromOntologyDocument(new File("examples/actual.omn"));
        OWLClassExpression child = ModalOWL.parse(o,"Child");
        OWLClassExpression adult = ModalOWL.parse(o,"Adult");
        OWLAxiom back = df.getOWLSubClassOfAxiom(child,possible(df.getOWLObjectIntersectionOf(adult,possible(child))));
        OWLAxiom law = df.getOWLSubClassOfAxiom(child,possible(possible(adult)));
        OWLReasoner el = ModalOWL.elReasonerFactory().createNonBufferingReasoner(o);
        OWLReasoner dl = ModalOWL.dlReasonerFactory().createNonBufferingReasoner(o);
        try {
            require(el.getReasonerName().equals("Modal EL") && dl.getReasonerName().equals("Modal DL"),
                "distinct OWLAPI names");
            require(el.isEntailed(law) && dl.isEntailed(law),"both engines support S4 possibility");
            require(!el.isEntailed(back) && dl.isEntailed(back),"only S5 guarantees a return to the origin");
            reject(() -> el.isSatisfiable(necessary(child)),"Expression: necessarily Child","Modal DL");
            OWLAxiom box = df.getOWLSubClassOfAxiom(child,necessary(possible(child)));
            m.addAxiom(o,box);
            reject(el::isConsistent,"Axiom: Child SubClassOf necessarily","Modal DL");
            require(dl.isConsistent() && dl.isEntailed(box),"DL accepts a box");
            m.removeAxiom(o,box);
            require(el.isConsistent() && !el.isEntailed(back),"EL recovers after an invalid edit");
            OWLAxiom complement = df.getOWLSubClassOfAxiom(cls("A"),df.getOWLObjectComplementOf(cls("B")));
            m.addAxiom(o,complement);
            reject(el::isConsistent,"Class negation","DisjointClasses(A B)");
            require(dl.isConsistent(),"DL accepts negation");
        } finally { el.dispose(); dl.dispose(); }
        rangeInheritance();
        String error = cliRejection("--el","satisfiable","examples/actual.ttl","necessarily Child");
        require(error.contains("Modal EL") && error.contains("Modal DL") && error.contains("necessarily Child"),error);
    }

    private static void rangeInheritance() throws Exception {
        OWLOntologyManager m = manager();
        OWLObjectProperty r = df.getOWLObjectProperty(IRI.create(BASE+"r"));
        OWLObjectProperty s = df.getOWLObjectProperty(IRI.create(BASE+"s"));
        OWLObjectProperty t = df.getOWLObjectProperty(IRI.create(BASE+"t"));
        OWLObjectProperty u = df.getOWLObjectProperty(IRI.create(BASE+"u"));
        OWLClassExpression body = possible(cls("WeatherEvent"));
        OWLAxiom range = df.getOWLObjectPropertyRangeAxiom(t,body);
        OWLOntology o = m.createOntology(Set.of(df.getOWLSubPropertyChainOfAxiom(List.of(r,s),t),range));
        OWLReasoner el = ModalOWL.elReasonerFactory().createNonBufferingReasoner(o);
        try {
            reject(el::isConsistent,"last property s","s Range possibly WeatherEvent");
            m.removeAxiom(o,range);
            m.addAxioms(o,Set.of(df.getOWLEquivalentObjectPropertiesAxiom(t,u),df.getOWLObjectPropertyRangeAxiom(u,body)));
            reject(el::isConsistent,"last property s","s Range possibly WeatherEvent");
            m.addAxiom(o,df.getOWLObjectPropertyRangeAxiom(s,body));
            require(el.isConsistent(),"EL accepts the matching range on the last property");
        } finally { el.dispose(); }
    }

    private static void reject(Runnable action, String... expected) {
        try { action.run(); throw new AssertionError("Modal EL silently accepted a DL input"); }
        catch (ProfileViolation e) {
            String message = e.getMessage();
            require(message.contains("Modal EL") && !message.contains("ModalOWLPossibilityMarker"),message);
            for (String part : expected) require(message.contains(part),message);
        }
    }
}
