package org.modalowl;

import java.io.File;
import java.util.*;
import org.semanticweb.owlapi.formats.*;
import org.semanticweb.owlapi.io.*;
import org.semanticweb.owlapi.model.*;
import org.semanticweb.owlapi.reasoner.*;
import static org.modalowl.IntegrationTest.*;

/** Test both the one-ontology counterpart translation and separate local
 * worlds, forcing the latter with a rigid name or the universal property. */
final class S5Test {
    private static final OWLClass A = cls("A"), B = cls("B"), C = cls("C");
    private static final OWLNamedIndividual a = df.getOWLNamedIndividual(IRI.create(BASE+"alice"));
    private static final OWLNamedIndividual b = df.getOWLNamedIndividual(IRI.create(BASE+"bob"));
    private static final OWLObjectProperty r = df.getOWLObjectProperty(IRI.create(BASE+"r"));
    private static final OWLObjectProperty s = df.getOWLObjectProperty(IRI.create(BASE+"s"));
    private static final OWLClassExpression one = df.getOWLObjectOneOf(a);

    private static OWLClassExpression and(OWLClassExpression... cs) { return df.getOWLObjectIntersectionOf(cs); }
    private static OWLClassExpression or(OWLClassExpression... cs) { return df.getOWLObjectUnionOf(cs); }
    private static OWLClassExpression not(OWLClassExpression c) { return df.getOWLObjectComplementOf(c); }
    private static OWLSubClassOfAxiom sub(OWLClassExpression x, OWLClassExpression y) { return df.getOWLSubClassOfAxiom(x,y); }
    private static OWLClassAssertionAxiom fact(OWLClassExpression c) { return df.getOWLClassAssertionAxiom(c,a); }

    static void run() throws Exception {
        laws(false);
        laws(true);
        support();
        countedSuccessors();
        rigidity();
        localDL();
        syntax();
        annotatedNecessity();
        crew();
    }

    private static void laws(boolean rigid) throws Exception {
        OWLOntology o = manager().createOntology();
        if (rigid) o.getOWLOntologyManager().addAxiom(o,sub(one,df.getOWLThing()));
        OWLReasoner engine = new ReasonerInfo.Factory().createReasoner(o);
        try {
            String mode = rigid ? "rigid" : "counterpart";
            for (OWLClassExpression c : List.of(A,not(A),or(A,B))) {
                require(engine.isEntailed(sub(necessary(c),c)),"T box " + mode);
                require(engine.isEntailed(sub(c,possible(c))),"T diamond " + mode);
                require(engine.isEntailed(sub(possible(possible(c)),possible(c))),"4 diamond " + mode);
                require(engine.isEntailed(sub(necessary(c),necessary(necessary(c)))),"4 box " + mode);
                require(engine.isEntailed(sub(possible(c),necessary(possible(c)))),"5 " + mode);
                require(engine.isEntailed(sub(possible(necessary(c)),necessary(c))),"5 dual " + mode);
                require(engine.isEntailed(sub(c,necessary(possible(c)))),"B " + mode);
                require(engine.isEntailed(df.getOWLEquivalentClassesAxiom(necessary(c),not(possible(not(c))))),
                    "dual " + mode);
            }
            require(engine.isEntailed(sub(and(necessary(or(not(A),B)),possible(A)),possible(B))),"K " + mode);
            require(!engine.isEntailed(sub(possible(A),A)),"no collapse to actuality " + mode);
            require(!engine.isEntailed(sub(A,necessary(A))),"no promotion to box " + mode);
            require(!engine.isEntailed(sub(necessary(or(A,B)),or(necessary(A),necessary(B)))),"box union " + mode);
            require(engine.isSatisfiable(and(possible(A),possible(not(A)))),"distinct witnesses " + mode);
            require(!engine.isSatisfiable(and(A,possible(and(B,not(possible(A)))))),"symmetry under a conjunction " + mode);
            require(!engine.isSatisfiable(and(possible(and(A,necessary(not(B)))),possible(B))),"witness agreement " + mode);
            require(engine.isSatisfiable(necessary(or(A,not(A)))),"excluded middle " + mode);
        } finally { engine.dispose(); }
    }

    private static void support() throws Exception {
        OWLOntologyManager m = manager();
        OWLClass z = cls("Z");
        OWLOntology o = m.createOntology(Set.of(df.getOWLDeclarationAxiom(a),df.getOWLDisjointClassesAxiom(A,B),
            sub(A,possible(B)),sub(B,possible(A)),sub(C,possible(z)),sub(z,df.getOWLNothing())));
        OWLReasoner engine = new ReasonerInfo.Factory().createNonBufferingReasoner(o);
        try {
            require(engine.isSatisfiable(and(A,not(one))),"anonymous cycles can support each other");
            m.addAxiom(o,sub(B,df.getOWLObjectSomeValuesFrom(r,and(C,not(one)))));
            require(!engine.isSatisfiable(and(A,not(one))),"removing one impossible type invalidates its dependent");
            require(engine.isEntailed(sub(A,df.getOWLNothing())),"no surviving named or unnamed A");
            m.addAxiom(o,fact(possible(A)));
            require(!engine.isConsistent(),"a named witness needs a supported local model too");
        } finally { engine.dispose(); }
        // With U, a disjoint union of worlds would accidentally make the
        // actual singleton restriction apply in the other world.
        OWLObjectProperty u = df.getOWLTopObjectProperty();
        OWLClassExpression somewhere = df.getOWLObjectSomeValuesFrom(u,A);
        o = m.createOntology(Set.of(sub(somewhere,A),df.getOWLDisjointClassesAxiom(A,B)));
        engine = new ReasonerInfo.Factory().createReasoner(o);
        try {
            require(engine.isSatisfiable(and(A,possible(B))),"universal role stays in one world");
            require(!engine.isSatisfiable(and(A,possible(and(B,not(possible(A)))))),"no names and U");
        } finally { engine.dispose(); }
    }

    // The two-successor example from the DL paper. A nominal in the
    // query forces the joint world test even though the input
    // alone admits the counterpart translation.
    private static void countedSuccessors() throws Exception {
        OWLOntology o = manager().loadOntologyFromOntologyDocument(new File("examples/successors.omn"));
        OWLReasoner engine = ModalOWL.dlReasonerFactory().createReasoner(o);
        try {
            Expressions syntax = new Expressions(o);
            OWLNamedIndividual subject = syntax.getOWLIndividual("a");
            require(engine.isConsistent(),"a shared vector admits two distinct successors");
            for (String filler : List.of("necessarily possibly E","not {a} and necessarily possibly E")) {
                OWLClassExpression two = syntax.parse("r min 2 (" + filler + ")");
                require(engine.isEntailed(df.getOWLClassAssertionAxiom(two,subject)),
                    "both successors retain their modal type: " + filler);
            }
            require(!engine.isSatisfiable(syntax.parse("{a} and (r max 1 (possibly E))")),
                "equal vectors do not collapse cardinalities");
            require(!engine.isEntailed(df.getOWLClassAssertionAxiom(syntax.parse("r min 2 E"),subject))
                && engine.isSatisfiable(syntax.parse("{a} and (r min 2 E)")),
                "two actual E successors remain optional");
            require(!engine.isSatisfiable(syntax.parse("C")),"a positive Z bit lacks support");
        } finally { engine.dispose(); }
    }

    private static void rigidity() throws Exception {
        OWLOntologyManager m = manager();
        OWLClassExpression two = df.getOWLObjectOneOf(b);
        OWLReasoner disjoint = new ReasonerInfo.Factory().createReasoner(m.createOntology(Set.of(
            df.getOWLDisjointClassesAxiom(one,necessary(one),A))));
        try {
            require(disjoint.isConsistent() && disjoint.isEntailed(fact(possible(not(df.getOWLThing())))),
                "a rigid name can be absent, making its necessary nominal empty");
        } finally { disjoint.dispose(); }
        OWLOntology o = m.createOntology(Set.of(fact(A),fact(possible(not(A))),fact(necessary(or(A,B))),
            df.getOWLDisjointClassesAxiom(A,B),df.getOWLDeclarationAxiom(b)));
        OWLReasoner engine = new ReasonerInfo.Factory().createNonBufferingReasoner(o);
        try {
            require(engine.isConsistent(),"a rigid individual can change class");
            require(engine.isEntailed(fact(necessary(possible(A)))),"return to the actual world");
            require(engine.isEntailed(sub(one,possible(A))),"actual fact makes a necessary possibility");
            require(!engine.isEntailed(sub(one,A)),"the same fact is contingent");
            require(engine.isEntailed(fact(possible(B))),"box and a separate witness");
            require(engine.isEntailed(df.getOWLEquivalentClassesAxiom(one,necessary(one),possible(one))),
                "modal singleton equivalence");
            require(!engine.isEntailed(fact(necessary(not(two)))),"no unique name assumption");
            m.addAxiom(o,fact(possible(two)));
            require(engine.getSameIndividuals(a).contains(b),"equality in a witness is rigid");
            m.addAxiom(o,df.getOWLDifferentIndividualsAxiom(a,b));
            require(!engine.isConsistent(),"rigid names must agree at all witnesses");
        } finally { engine.dispose(); }
        // Decomposing all actual assertions as necessary singleton
        // inclusions would make the satisfiable case below inconsistent.
        o = m.createOntology(Set.of(fact(possible(A)),fact(possible(B)),df.getOWLDisjointClassesAxiom(A,B),
            sub(A,df.getOWLObjectHasValue(r,b)),df.getOWLObjectPropertyRangeAxiom(r,necessary(C)),
            df.getOWLNegativeObjectPropertyAssertionAxiom(r,a,b)));
        engine = new ReasonerInfo.Factory().createNonBufferingReasoner(o);
        try {
            require(engine.isConsistent() && engine.isEntailed(df.getOWLClassAssertionAxiom(C,b)),
                "necessary range imposed at a different witness reaches the point");
            require(engine.isEntailed(sub(two,C)),"necessary range in the hierarchy");
            m.addAxiom(o,df.getOWLClassAssertionAxiom(possible(not(C)),b));
            require(!engine.isConsistent(),"rigid modal truths synchronize all named individuals");
        } finally { engine.dispose(); }
    }

    private static void localDL() throws Exception {
        OWLOntologyManager m = manager();
        OWLClassExpression pair = df.getOWLObjectExactCardinality(2,r,A);
        OWLOntology o = m.createOntology(Set.of(df.getOWLSymmetricObjectPropertyAxiom(r),
            df.getOWLInverseObjectPropertiesAxiom(s,r),df.getOWLDisjointUnionAxiom(C,Set.of(A,B)),
            sub(A,df.getOWLObjectAllValuesFrom(r,B))));
        OWLReasoner engine = new ReasonerInfo.Factory().createNonBufferingReasoner(o);
        try {
            require(engine.isSatisfiable(necessary(pair)),"two distinct local successors allowed");
            require(engine.isEntailed(sub(possible(pair),possible(B))),"inverse edge and all-values restriction");
            require(engine.isEntailed(sub(df.getOWLObjectSomeValuesFrom(s,A),C)),"inverse and disjoint union");
            require(!engine.isSatisfiable(and(necessary(pair),df.getOWLObjectMaxCardinality(1,r,A))),
                "box propagates qualified counts");
            require(engine.isSatisfiable(and(possible(pair),df.getOWLObjectMaxCardinality(1,r,A))),
                "counts are local");
            require(!engine.isSatisfiable(and(A,df.getOWLObjectHasSelf(r))),"self and disjoint classes");
            m.addAxiom(o,df.getOWLFunctionalObjectPropertyAxiom(r));
            require(!engine.isSatisfiable(possible(pair)),"functionality holds everywhere");
        } finally { engine.dispose(); }

        OWLDataProperty d = df.getOWLDataProperty(IRI.create(BASE+"score"));
        OWLDataRange positive = df.getOWLDatatypeMinInclusiveRestriction(1);
        OWLClassExpression high = df.getOWLDataSomeValuesFrom(d,positive);
        OWLClassExpression low = df.getOWLDataHasValue(d,df.getOWLLiteral(0));
        o = m.createOntology(Set.of(df.getOWLFunctionalDataPropertyAxiom(d),fact(low),fact(possible(high))));
        engine = new ReasonerInfo.Factory().createNonBufferingReasoner(o);
        try {
            require(engine.isConsistent(),"a data value may change between worlds");
            require(engine.isEntailed(fact(not(high))),"datatype facet and actual functionality");
            require(engine.isEntailed(fact(necessary(possible(high)))),"facets in modal expressions");
            m.addAxiom(o,fact(necessary(df.getOWLDataAllValuesFrom(d,df.getOWLDataComplementOf(positive)))));
            require(!engine.isConsistent(),"necessary data complement rules out a possible value");
        } finally { engine.dispose(); }
    }

    private static void syntax() throws Exception {
        OWLOntologyManager m = manager();
        OWLOntology o = m.createOntology(Set.of(df.getOWLDeclarationAxiom(A),df.getOWLDeclarationAxiom(B),
            df.getOWLDeclarationAxiom(cls("possible")),df.getOWLDeclarationAxiom(cls("necessary")),
            df.getOWLDeclarationAxiom(r),df.getOWLDeclarationAxiom(a)));
        Expressions e = new Expressions(o);
        require(e.parse("possibly necessary").equals(possible(cls("necessary")))
            && e.parse("necessarily possible").equals(necessary(cls("possible"))),
            "former keywords are ordinary class names");
        require(e.parse("necessarily A or B").equals(or(necessary(A),B)),"box precedes or");
        require(e.parse("necessarily not A and B").equals(and(necessary(not(A)),B)),"box and not");
        require(e.parse("not necessarily A").equals(not(necessary(A))),"not and box");
        require(e.parse("possibly necessarily possibly A").equals(possible(necessary(possible(A)))),"mixed modalities");
        require(e.parse("necessarily r only possibly A").equals(necessary(df.getOWLObjectAllValuesFrom(r,possible(A)))),
            "modal filler");
        require(e.parse("possibly inverse r some necessarily A").equals(possible(
            df.getOWLObjectSomeValuesFrom(r.getInverseProperty(),necessary(A)))),"inverse restriction");
        require(e.parse("possibly INVERSE (r) SOME necessarily A").equals(possible(
            df.getOWLObjectSomeValuesFrom(r.getInverseProperty(),necessary(A)))),"parenthesized inverse property");
        require(e.parse("necessarily inverse (r) MAX 1 OR B").equals(or(necessary(
            df.getOWLObjectMaxCardinality(1,r.getInverseProperty())),B)),"inverse count and precedence");
        require(e.parse("possibly NOT A AND B").equals(and(possible(not(A)),B)),"ordinary keyword case");
        require(e.parse("necessarily r exactly 2 possibly A and B").equals(and(necessary(
            df.getOWLObjectExactCardinality(2,r,possible(A))),B)),"qualified cardinality");
        require(e.parse("necessarily r max 1 or B").equals(or(necessary(df.getOWLObjectMaxCardinality(1,r)),B)),
            "unqualified cardinality");
        require(e.parse("necessarily {alice}").equals(necessary(one)),"nominal operand");
        String ordinary = "'necessarily' :possibly <urn:necessarily> \"possibly storm\" # necessarily";
        require(Manchester.read(ordinary).equals(ordinary),"quoted or prefixed names and comments");
        for (String quote : List.of("\"","'")) {
            String longText = quote + ("possibly \\" + quote + " necessarily ").repeat(1000) + quote;
            require(Manchester.read(longText + " possibly A").equals(longText + " " + Manchester.read("possibly A")),
                "long escaped string before an operator");
        }
        for (String keyword : List.of("possibly","necessarily")) {
            try { e.parse(keyword); throw new AssertionError("missing operand after " + keyword); }
            catch (IllegalArgumentException expected) {
                require(expected.getMessage().equals("Missing operand after " + keyword),expected.toString());
            }
        }

        OWLClass diamond = cls("possibly"), box = cls("necessarily");
        m.addAxioms(o,Set.of(df.getOWLDeclarationAxiom(diamond),df.getOWLDeclarationAxiom(box),
            df.getOWLSubClassOfAxiom(A,possible(diamond)),df.getOWLSubClassOfAxiom(diamond,box),
            df.getOWLSubClassOfAxiom(possible(box),diamond),df.getOWLSubClassOfAxiom(necessary(diamond),possible(box))));
        Expressions names = new Expressions(o);
        require(names.parse("possibly 'possibly'").equals(possible(diamond))
            && names.parse("'necessarily'").equals(box),"quoted operator names");
        ManchesterSyntaxDocumentFormat format = new ManchesterSyntaxDocumentFormat();
        format.setDefaultPrefix(BASE);
        StringDocumentTarget out = new StringDocumentTarget();
        m.saveOntology(o,format,out);
        OWLOntology copy = manager().loadOntologyFromOntologyDocument(new StringDocumentSource(out.toString()));
        require(copy.getLogicalAxioms().equals(o.getLogicalAxioms()),"default-prefix modal names\n" + out);

        for (String bad : List.of("[] owl:necessityOf :A, :B", "[] owl:necessityOf :A ; owl:possibilityOf :B",
                "[] owl:necessityOf :A ; owl:complementOf :B", "[] owl:necessityOf \"A\"",
                ":B owl:necessityOf :A", "_:x owl:necessityOf _:x", "[] owl:necessityOf []",
                "_:x owl:necessityOf _:y . _:y owl:possibilityOf _:x",
                "_:x owl:necessityOf [ owl:intersectionOf (:A _:x) ]")) {
            String doc = "@prefix owl: <http://www.w3.org/2002/07/owl#> . @prefix : <urn:test:> . " + bad + " .";
            try { manager().loadOntologyFromOntologyDocument(new StringDocumentSource(doc)); throw new AssertionError(bad); }
            catch (OWLRuntimeException expected) { require(expected.getMessage().contains("operand"),expected.toString()); }
        }
    }

    // No ontology IRI and no possibility token. In particular the modal
    // loader must be selected even when the only modal syntax is necessity.
    private static void annotatedNecessity() throws Exception {
        OWLOntologyManager m = manager();
        OWLDataProperty d = df.getOWLDataProperty(IRI.create(BASE+"code"));
        OWLClassExpression x = necessary(df.getOWLObjectMinCardinality(2,r.getInverseProperty(),A));
        OWLClassExpression y = necessary(not(B));
        Set<OWLAnnotation> annotations = Set.of(df.getOWLAnnotation(df.getRDFSLabel(),
            df.getOWLLiteral("necessary property")));
        OWLOntology o = m.createOntology(Set.of(df.getOWLDeclarationAxiom(A),df.getOWLDeclarationAxiom(B),
            df.getOWLDeclarationAxiom(r),df.getOWLDeclarationAxiom(d),
            df.getOWLHasKeyAxiom(x,Set.of(d,r.getInverseProperty()),annotations),
            df.getOWLEquivalentClassesAxiom(x,y,annotations),df.getOWLDisjointClassesAxiom(Set.of(x,y),annotations),
            df.getOWLSubClassOfAxiom(x,y,annotations),df.getOWLObjectPropertyDomainAxiom(r,x,annotations),
            df.getOWLObjectPropertyRangeAxiom(r,y,annotations)));
        for (OWLDocumentFormat format : List.of(new ManchesterSyntaxDocumentFormat(),
                new RDFXMLDocumentFormat(),new TurtleDocumentFormat())) {
            StringDocumentTarget out = new StringDocumentTarget();
            m.saveOntology(o,format,out);
            require(!out.toString().contains("ModalOWLPossibilityMarker"),"marker leaked into " + format);
            OWLOntologyManager loader = manager();
            OWLOntology copy = loader.loadOntologyFromOntologyDocument(new StringDocumentSource(out.toString()));
            require(loader.getOntologyFormat(copy) instanceof ModalFormats.Format,"missed necessity in " + format);
            require(copy.getLogicalAxioms().equals(o.getLogicalAxioms()),"annotated round trip " + format + "\n" + out);
            require(copy.getObjectPropertiesInSignature().equals(o.getObjectPropertiesInSignature()),
                "temporary property leaked into " + format);
        }
    }

    private static void crew() throws Exception {
        Set<OWLLogicalAxiom> expected = null;
        for (String path : List.of("examples/crew.omn","examples/crew.ttl")) {
            OWLOntologyManager m = manager();
            OWLOntology o = m.loadOntologyFromOntologyDocument(new File(path));
            Expressions e = new Expressions(o);
            if (expected == null) expected = o.getLogicalAxioms();
            require(expected.equals(o.getLogicalAxioms()),"crew examples differ " + o.getLogicalAxioms());
            OWLReasoner engine = new ReasonerInfo.Factory().createReasoner(o);
            try {
                OWLNamedIndividual sky = e.getOWLIndividual("sky"), lee = e.getOWLIndividual("lee");
                for (String c : List.of("necessarily (Pilot or Navigator)","necessarily possibly Pilot",
                        "necessarily possibly Navigator","not necessarily Pilot","not necessarily Navigator"))
                    require(engine.isEntailed(df.getOWLClassAssertionAxiom(e.parse(c),sky)),path + " sky " + c);
                require(engine.isEntailed(df.getOWLClassAssertionAxiom(e.parse("worksWith value sky"),lee)),
                    "symmetry at the point");
                require(!engine.isEntailed(df.getOWLClassAssertionAxiom(e.parse("necessarily (worksWith value sky)"),lee)),
                    "symmetry does not force persistence");
            } finally { engine.dispose(); }
            for (OWLDocumentFormat format : List.of(new ManchesterSyntaxDocumentFormat(),
                    new RDFXMLDocumentFormat(),new TurtleDocumentFormat())) {
                StringDocumentTarget out = new StringDocumentTarget();
                m.saveOntology(o,format,out);
                require(!out.toString().contains("ModalOWLPossibilityMarker"),"marker leaked");
                OWLOntology copy = manager().loadOntologyFromOntologyDocument(new StringDocumentSource(out.toString()));
                require(copy.getLogicalAxioms().equals(expected),"crew round trip " + format + "\n" + out);
            }
        }
    }
}
