package org.modalowl;

import java.io.File;
import java.util.*;
import org.semanticweb.owlapi.formats.*;
import org.semanticweb.owlapi.io.*;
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

    // Run once without any names, then with a nominal forcing the general
    // procedure. Both must inspect absent objects inside modal operands.
    private static void complement(boolean rigid) throws Exception {
        OWLOntologyManager m = manager();
        OWLOntology o = m.createOntology();
        OWLNamedIndividual a = name("a");
        OWLClassExpression one = df.getOWLObjectOneOf(a);
        OWLClassExpression absent = df.getOWLObjectComplementOf(top);
        OWLClassExpression canVanish = possible(absent);
        OWLClassExpression persists = necessary(top);
        OWLClass c = cls("C");
        OWLObjectProperty p = df.getOWLObjectProperty(IRI.create(BASE+"role"));
        if (rigid) m.addAxiom(o,df.getOWLSubClassOfAxiom(one,c));
        // This inclusion is vacuous even if there are absent objects.
        m.addAxiom(o,df.getOWLSubClassOfAxiom(absent,bottom));
        OWLReasoner r = ModalOWL.dlReasonerFactory().createNonBufferingReasoner(o);
        try {
            require(!r.isSatisfiable(absent) && r.isSatisfiable(canVanish),
                "local witnesses and outer complement, rigid = " + rigid);
            require(r.isEntailed(df.getOWLEquivalentClassesAxiom(canVanish,df.getOWLObjectComplementOf(persists)))
                && !r.isEntailed(df.getOWLSubClassOfAxiom(top,persists)),"persistence is contingent and dual");
            require(r.isEntailed(df.getOWLEquivalentClassesAxiom(absent,bottom))
                && !r.isEntailed(df.getOWLSubClassOfAxiom(canVanish,possible(bottom))),
                "equivalence on present objects does not permit substitution under a modality");
            require(!r.isSatisfiable(necessary(absent)) && !r.isSatisfiable(possible(bottom)),
                "absence cannot hold here and bottom cannot hold anywhere");
            require(r.isSatisfiable(possible(df.getOWLObjectIntersectionOf(absent,possible(top),
                df.getOWLObjectComplementOf(c),necessary(possible(top))))),
                "nested modalities can look back from a world of absence");
            require(!r.isSatisfiable(possible(df.getOWLObjectIntersectionOf(absent,c))),
                "a local class cannot contain an absent object");
            require(!r.isSatisfiable(df.getOWLObjectSomeValuesFrom(p,absent))
                && !r.isSatisfiable(df.getOWLObjectMinCardinality(1,p,absent))
                && !r.isSatisfiable(df.getOWLObjectSomeValuesFrom(universal,absent)),
                "absent objects cannot be successors, even via the universal role");
            if (rigid) {
                require(r.isSatisfiable(df.getOWLObjectIntersectionOf(one,canVanish))
                    && !r.isEntailed(df.getOWLClassAssertionAxiom(necessary(c),a))
                    && r.isEntailed(df.getOWLClassAssertionAxiom(necessary(df.getOWLObjectUnionOf(absent,c)),a)),
                    "a nominal inclusion applies wherever the named individual exists");
                require(!r.isSatisfiable(possible(df.getOWLObjectIntersectionOf(absent,one)))
                    && r.isEntailed(df.getOWLEquivalentClassesAxiom(one,possible(one))),
                    "nominals are empty away from their object, local possibility preserves identity");
            }
            m.addAxiom(o,df.getOWLSubClassOfAxiom(top,persists));
            require(r.isConsistent() && !r.isSatisfiable(canVanish)
                && r.isEntailed(df.getOWLSubClassOfAxiom(canVanish,bottom)),
                "a persistence law prevents possible absence");
        } finally { r.dispose(); }
    }

    // A local definition of Absent agrees with bottom on all present
    // objects. Modal operators must still evaluate the original operand.
    private static void complementRoundTrip() throws Exception {
        OWLOntologyManager m = manager();
        OWLClass absent = cls("Absent"), vanishing = cls("CanVanish"), impossible = cls("Impossible");
        OWLClassExpression outside = df.getOWLObjectComplementOf(top);
        OWLOntology source = m.createOntology(Set.of(
            df.getOWLEquivalentClassesAxiom(absent,outside),
            df.getOWLEquivalentClassesAxiom(vanishing,possible(outside)),
            df.getOWLEquivalentClassesAxiom(impossible,possible(absent))));
        for (OWLDocumentFormat format : List.of(new ManchesterSyntaxDocumentFormat(),
                new TurtleDocumentFormat(),new RDFXMLDocumentFormat())) {
            StringDocumentTarget out = new StringDocumentTarget();
            m.saveOntology(source,format,out);
            OWLOntology copy = manager().loadOntologyFromOntologyDocument(new StringDocumentSource(out.toString()));
            require(copy.getLogicalAxioms().equals(source.getLogicalAxioms()),"outer complement round trip " + format);
            OWLReasoner r = ModalOWL.dlReasonerFactory().createReasoner(copy);
            try {
                Node<OWLClass> empty = r.getUnsatisfiableClasses();
                require(empty.contains(absent) && empty.contains(impossible) && !empty.contains(vanishing),
                    "only present objects can belong to a named class in " + format);
                OWLClassExpression q = new Expressions(copy).parse("possibly (not owl:Thing)");
                require(r.isSatisfiable(q) && r.getEquivalentClasses(q).contains(vanishing),
                    "classification preserves possible absence in " + format);
            } finally { r.dispose(); }
        }
    }

    private static void sharedDomain() throws Exception {
        OWLNamedIndividual a = name("a");
        OWLClassExpression one = df.getOWLObjectOneOf(a);
        OWLObjectProperty p = df.getOWLObjectProperty(IRI.create(BASE+"role"));
        OWLOntologyManager m = manager();
        OWLOntology o = m.createOntology(Set.of(
            df.getOWLClassAssertionAxiom(df.getOWLObjectMinCardinality(2,p,df.getOWLObjectComplementOf(one)),a),
            df.getOWLClassAssertionAxiom(possible(df.getOWLObjectAllValuesFrom(universal,one)),a)));
        OWLReasoner r = ModalOWL.dlReasonerFactory().createNonBufferingReasoner(o);
        try {
            require(r.isConsistent(),"two unnamed successors can both be absent in a singleton world");
            m.addAxiom(o,df.getOWLSubClassOfAxiom(top,necessary(top)));
            require(!r.isConsistent(),"the same two persistent successors cannot fit in a singleton world");
        } finally { r.dispose(); }

        // At most one object can be C at any one world. Three distinct
        // unnamed objects with the same modal type can take turns being C.
        OWLClass c = cls("C");
        OWLObjectProperty q = df.getOWLObjectProperty(IRI.create(BASE+"slot"));
        o = m.createOntology(Set.of(df.getOWLInverseFunctionalObjectPropertyAxiom(q),
            df.getOWLSubClassOfAxiom(c,df.getOWLObjectHasValue(q,a)),
            df.getOWLClassAssertionAxiom(df.getOWLObjectMinCardinality(3,p,
                df.getOWLObjectIntersectionOf(df.getOWLObjectComplementOf(one),necessary(top),possible(c))),a)));
        r = ModalOWL.dlReasonerFactory().createReasoner(o);
        try {
            require(r.isConsistent(),"witness permutations preserve distinct anonymous identities");
        } finally { r.dispose(); }

        OWLClass x = cls("X"), y = cls("Y"), z = cls("Z");
        o = m.createOntology(Set.of(df.getOWLDisjointClassesAxiom(c,x,y,z),
            df.getOWLClassAssertionAxiom(df.getOWLObjectIntersectionOf(c,possible(x),possible(y),possible(z)),a),
            // Require an unnamed object that cannot be padded with absent
            // slots, so the joint test must grow beyond two worlds.
            df.getOWLClassAssertionAxiom(df.getOWLObjectSomeValuesFrom(p,
                df.getOWLObjectIntersectionOf(df.getOWLObjectComplementOf(one),necessary(top))),a)));
        r = ModalOWL.dlReasonerFactory().createReasoner(o);
        try {
            require(r.isConsistent(),"a rigid name can require four different worlds");
        } finally { r.dispose(); }
    }

    static void dl() throws Exception {
        complement(false);
        complement(true);
        complementRoundTrip();
        sharedDomain();
        OWLNamedIndividual a = name("a"), b = name("b");
        OWLClassExpression one = df.getOWLObjectOneOf(a);
        OWLClassExpression without = df.getOWLObjectComplementOf(here(a));
        OWLObjectProperty p = df.getOWLObjectProperty(IRI.create(BASE+"p"));
        OWLOntologyManager m = manager();
        OWLOntology o = m.createOntology();
        // Every live object has a reflexive p-edge. An absent identity
        // cannot contribute a value, a counterexample to 'only', or a count.
        OWLClassExpression witness = df.getOWLObjectIntersectionOf(top,without,
            df.getOWLObjectAllValuesFrom(universal,df.getOWLObjectComplementOf(one)),
            df.getOWLObjectMaxCardinality(0,p,one),
            df.getOWLObjectComplementOf(df.getOWLObjectHasValue(p,a)));
        m.addAxioms(o,Set.of(df.getOWLReflexiveObjectPropertyAxiom(p),
            df.getOWLFunctionalObjectPropertyAxiom(p),
            df.getOWLObjectPropertyRangeAxiom(p,cls("InRange")),
            df.getOWLClassAssertionAxiom(possible(witness),b),
            df.getOWLClassAssertionAxiom(necessary(df.getOWLObjectUnionOf(df.getOWLObjectComplementOf(top),cls("Always"))),a)));
        OWLReasoner r = ModalOWL.dlReasonerFactory().createNonBufferingReasoner(o);
        try {
            require(r.isConsistent() && !r.isSatisfiable(without),"guarded restrictions on absent names");
            require(r.isEntailed(df.getOWLSubClassOfAxiom(top,cls("InRange"))),"range covers the local domain");
            require(r.isEntailed(df.getOWLSubClassOfAxiom(one,cls("Always")))
                && !r.isEntailed(df.getOWLSubClassOfAxiom(one,necessary(one))),"membership wherever present need not force persistence");
            require(r.isEntailed(df.getOWLDifferentIndividualsAxiom(a,b))
                && !r.isEntailed(df.getOWLClassAssertionAxiom(necessary(here(a)),b)),
                "a can be absent where b exists, so the names must differ");
            OWLAxiom disjoint = df.getOWLDisjointClassesAxiom(one,possible(one));
            m.addAxiom(o,disjoint);
            require(!r.isConsistent(),"a local nominal always implies its possibility");
            m.removeAxiom(o,disjoint);
            require(r.isConsistent(),"removing the clash restores consistency");
            m.addAxiom(o,df.getOWLSameIndividualAxiom(a,b));
            require(!r.isConsistent(),"global equality forces co-presence");
        } finally { r.dispose(); }
    }
}
