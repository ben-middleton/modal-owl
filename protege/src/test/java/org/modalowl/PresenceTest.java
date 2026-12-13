package org.modalowl;

import java.io.File;
import java.util.*;
import org.semanticweb.owlapi.model.*;
import org.semanticweb.owlapi.reasoner.*;
import static org.modalowl.IntegrationTest.*;

/** Rigid identity, actual existence, and nonpersistent local domains. */
final class PresenceTest {
    private static final OWLClass top = df.getOWLThing(), bottom = df.getOWLNothing();
    private static final OWLObjectProperty universal = df.getOWLTopObjectProperty();

    private static OWLNamedIndividual name(String local) {
        return df.getOWLNamedIndividual(IRI.create("https://example.org/presence#" + local));
    }

    private static OWLClassExpression here(OWLNamedIndividual a) {
        return df.getOWLObjectSomeValuesFrom(universal,df.getOWLObjectOneOf(a));
    }

    static void run(OWLReasonerFactory factory) throws Exception {
        OWLNamedIndividual lab = name("lab"), backup = name("backup"), station = name("station");
        OWLClassExpression one = df.getOWLObjectOneOf(lab), present = here(lab);
        OWLAxiom persistence = df.getOWLSubClassOfAxiom(top,present);
        for (String file : List.of("examples/presence.omn","examples/presence.ttl")) {
            OWLOntologyManager m = manager();
            OWLOntology o = m.loadOntologyFromOntologyDocument(new File(file));
            OWLClassExpression missing = new Expressions(o).parse("WithoutLab");
            OWLReasoner r = factory.createNonBufferingReasoner(o);
            try {
                require(r.isConsistent(),"station can outlast the lab in " + file);
                require(r.isEntailed(df.getOWLClassAssertionAxiom(here(backup),station)),
                    "declared-only name is present at the point");
                require(r.getInstances(top,false).getFlattened().equals(Set.of(station,lab,backup)),
                    "all and only public names in actual instances");
                require(r.isEntailed(df.getOWLClassAssertionAxiom(present,station))
                    && !r.isEntailed(persistence),"universal role tracks the local domain");
                require(!r.isSatisfiable(missing) && !r.isEntailed(df.getOWLSubClassOfAxiom(missing,bottom)),
                    "the lab can be absent only away from the point");
                require(r.isEntailed(df.getOWLSubClassOfAxiom(possible(one),one))
                    && r.isEntailed(df.getOWLSubClassOfAxiom(one,possible(one))),"identity survives a modal step");
                m.addAxiom(o,persistence);
                require(!r.isConsistent(),"explicit lab persistence contradicts the required witness");
                m.removeAxiom(o,persistence);
                require(r.isConsistent(),"local domains restored after removing persistence");
            } finally { r.dispose(); }
        }

        OWLOntologyManager m = manager();
        OWLOntology source = m.loadOntologyFromOntologyDocument(new File("examples/presence.omn"));
        OWLOntology root = m.createOntology();
        m.applyChange(new AddImport(root,df.getOWLImportsDeclaration(source.getOntologyID().getOntologyIRI().get())));
        OWLReasoner buffered = factory.createReasoner(root);
        try {
            require(buffered.isConsistent() && buffered.getInstances(top,false).containsEntity(backup),
                "an imported declaration contributes an actual name");
            m.addAxiom(source,persistence);
            require(buffered.isConsistent(),"imported persistence law is buffered");
            buffered.flush();
            require(!buffered.isConsistent(),"imported persistence law takes effect on flush");
            m.removeAxiom(source,persistence);
            buffered.flush();
            require(buffered.isConsistent(),"removing the imported law restores the witness");
        } finally { buffered.dispose(); }

        // A one-way inclusion forces identity at the point. The reverse
        // inclusion then holds in every world, including in the hierarchy.
        OWLClass x = cls("LabClass"), y = cls("StationClass");
        OWLOntology names = m.createOntology(Set.of(df.getOWLEquivalentClassesAxiom(x,one),
            df.getOWLEquivalentClassesAxiom(y,df.getOWLObjectOneOf(station)),
            df.getOWLSubClassOfAxiom(x,y)));
        OWLReasoner aliases = factory.createReasoner(names);
        try {
            require(aliases.isConsistent() && aliases.getSameIndividuals(lab).contains(station),
                "implicit actual presence forces equality without explicit facts");
            require(aliases.getEquivalentClasses(y).contains(x) && !aliases.isEntailed(persistence),
                "the hierarchy shares equality but allows both names to be absent");
        } finally { aliases.dispose(); }

        OWLOntology o = m.createOntology();
        OWLReasoner r = factory.createNonBufferingReasoner(o);
        try {
            require(r.isEntailed(df.getOWLClassAssertionAxiom(present,station))
                && !r.isEntailed(persistence),"query-only names are actual, with no persistence law");
            require(r.getInstances(top,false).isEmpty(),"fresh individuals do not leak between queries");
            OWLAxiom ban = df.getOWLSubClassOfAxiom(one,bottom);
            m.addAxiom(o,ban);
            require(!r.isConsistent(),"a name used only in a law still exists at the point");
            m.removeAxiom(o,ban);
            OWLAxiom denial = df.getOWLNegativeObjectPropertyAssertionAxiom(universal,station,lab);
            m.addAxiom(o,denial);
            require(!r.isConsistent(),"no actual pair can lack the universal edge");
            m.removeAxiom(o,denial);
            OWLObjectProperty edge = df.getOWLObjectProperty(IRI.create(BASE + "edge"));
            m.addAxioms(o,Set.of(df.getOWLNegativeObjectPropertyAssertionAxiom(edge,station,lab),
                df.getOWLSameIndividualAxiom(station,lab)));
            require(r.isConsistent() && r.getSameIndividuals(station).contains(lab),
                "an edge denial alone permits aliases");
        } finally { r.dispose(); }
    }

    static void dl() throws Exception {
        OWLNamedIndividual a = name("a"), b = name("b");
        OWLClassExpression one = df.getOWLObjectOneOf(a);
        OWLClassExpression without = df.getOWLObjectComplementOf(here(a));
        OWLObjectProperty p = df.getOWLObjectProperty(IRI.create(BASE+"p"));
        OWLOntologyManager m = manager();
        OWLOntology o = m.createOntology();
        // Every live object has a reflexive p-edge. An absent identity
        // cannot contribute a value, a counterexample to 'only', or a count.
        OWLClassExpression witness = df.getOWLObjectIntersectionOf(without,
            df.getOWLObjectAllValuesFrom(universal,df.getOWLObjectComplementOf(one)),
            df.getOWLObjectMaxCardinality(0,p,one),
            df.getOWLObjectComplementOf(df.getOWLObjectHasValue(p,a)));
        m.addAxioms(o,Set.of(df.getOWLReflexiveObjectPropertyAxiom(p),
            df.getOWLFunctionalObjectPropertyAxiom(p),
            df.getOWLObjectPropertyRangeAxiom(p,cls("InRange")),
            df.getOWLClassAssertionAxiom(possible(witness),b),
            df.getOWLClassAssertionAxiom(necessary(cls("Always")),a)));
        OWLReasoner r = ModalOWL.dlReasonerFactory().createNonBufferingReasoner(o);
        try {
            require(r.isConsistent() && !r.isSatisfiable(without),"guarded restrictions on absent names");
            require(r.isEntailed(df.getOWLSubClassOfAxiom(top,cls("InRange"))),"range covers the local domain");
            require(r.isEntailed(df.getOWLSubClassOfAxiom(one,cls("Always")))
                && r.isEntailed(df.getOWLSubClassOfAxiom(one,necessary(one))),"necessity at each occurrence");
            require(r.isEntailed(df.getOWLDifferentIndividualsAxiom(a,b))
                && !r.isEntailed(df.getOWLClassAssertionAxiom(necessary(here(a)),b)),
                "a can be absent where b exists, so the names must differ");
            OWLAxiom disjoint = df.getOWLDisjointClassesAxiom(one,necessary(one));
            m.addAxiom(o,disjoint);
            require(!r.isConsistent(),"disjointness survives simplification of the two operands to one");
            m.removeAxiom(o,disjoint);
            require(r.isConsistent(),"removing the clash restores consistency");
            m.addAxiom(o,df.getOWLSameIndividualAxiom(a,b));
            require(!r.isConsistent(),"global equality forces co-presence");
        } finally { r.dispose(); }
    }
}
