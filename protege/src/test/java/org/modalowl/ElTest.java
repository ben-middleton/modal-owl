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
        propertyViews();
        String error = cliRejection("--el","satisfiable","examples/actual.ttl","necessarily Child");
        require(error.contains("Modal EL") && error.contains("Modal DL") && error.contains("necessarily Child"),error);
    }

    private static void propertyViews() throws Exception {
        OWLOntologyManager m = manager();
        OWLOntology o = m.loadOntologyFromOntologyDocument(new File("examples/library.omn"));
        Expressions e = new Expressions(o);
        OWLObjectProperty borrows = e.getOWLObjectProperty("borrows"), loans = e.getOWLObjectProperty("loans");
        OWLObjectProperty handles = e.getOWLObjectProperty("handles"), returns = e.getOWLObjectProperty("returns");
        OWLObjectProperty impossible = df.getOWLObjectProperty(IRI.create(BASE+"impossible"));
        OWLDataProperty id = e.getOWLDataProperty("id");
        OWLNamedIndividual reader = e.getOWLIndividual("Rita"), book = e.getOWLIndividual("Hamlet");
        OWLNamedIndividual copy = e.getOWLIndividual("Copy");
        OWLAxiom sub = df.getOWLSubObjectPropertyOfAxiom(borrows,handles);
        OWLAxiom data = df.getOWLDataPropertyAssertionAxiom(e.getOWLDataProperty("code"),book,"HB-7");
        m.addAxiom(o,df.getOWLObjectPropertyDomainAxiom(impossible,df.getOWLNothing()));
        OWLReasoner el = ModalOWL.elReasonerFactory().createReasoner(o);
        try {
            el.precomputeInferences(InferenceType.CLASS_HIERARCHY,InferenceType.CLASS_ASSERTIONS);
            require(el.getSuperObjectProperties(loans,true).getFlattened().equals(Set.of(handles))
                && el.getSubObjectProperties(handles,true).getFlattened().equals(Set.of(borrows,loans))
                && el.getEquivalentObjectProperties(loans).contains(borrows),"direct parents and equivalent properties");
            require(el.getBottomObjectPropertyNode().contains(impossible),"unsatisfiable property");
            require(!el.getSubObjectProperties(df.getOWLTopObjectProperty(),false)
                .containsEntity(df.getOWLObjectProperty(Compiler.MODAL_ROLE)),"marker in role hierarchy");
            require(el.getObjectPropertyValues(reader,handles).getFlattened().equals(Set.of(book,copy))
                && el.getObjectPropertyValues(copy,loans.getInverseProperty()).containsEntity(reader),"inferred actual edges");
            require(el.getObjectPropertyValues(reader,returns).isEmpty(),"possible edge shown as actual");
            require(el.getDataPropertyValues(copy,id).equals(Set.of(df.getOWLLiteral("HB-7"))),"actual literals");
            require(el.isPrecomputed(InferenceType.CLASS_HIERARCHY) && el.isPrecomputed(InferenceType.CLASS_ASSERTIONS),
                "value and property probes invalidated class caches");
            m.removeAxioms(o,Set.of(sub,data));
            require(el.getSuperObjectProperties(loans,true).containsEntity(handles)
                && !el.getDataPropertyValues(book,id).isEmpty(),"buffered property changes");
            el.flush();
            require(!el.getSuperObjectProperties(loans,false).containsEntity(handles)
                && el.getObjectPropertyValues(reader,handles).isEmpty()
                && el.getDataPropertyValues(book,id).isEmpty(),"stale properties or values after flush");
        } finally { el.dispose(); }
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
