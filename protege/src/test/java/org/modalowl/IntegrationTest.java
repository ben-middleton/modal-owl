package org.modalowl;

import java.io.*;
import java.nio.charset.StandardCharsets;
import java.nio.file.*;
import org.semanticweb.owlapi.formats.*;
import java.util.*;
import org.semanticweb.owlapi.vocab.Namespaces;
import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.io.*;
import org.semanticweb.owlapi.model.*;
import org.semanticweb.owlapi.reasoner.*;
import org.semanticweb.owlapi.util.SimpleIRIMapper;

public final class IntegrationTest {
    static final OWLDataFactory df = OWLManager.getOWLDataFactory();
    static final String BASE = "https://example.org/weather#";
    static OWLOntologyManager manager() {
        OWLOntologyManager m = OWLManager.createOWLOntologyManager();
        ModalOWL.install(m);
        return m;
    }
    static OWLClass cls(String name) { return df.getOWLClass(IRI.create(BASE + name)); }
    static OWLClassExpression possible(OWLClassExpression c) {
        return ModalOWL.possible(c);
    }
    static OWLClassExpression necessary(OWLClassExpression c) {
        return ModalOWL.necessary(c);
    }
    static void require(boolean ok, String message) { if (!ok) throw new AssertionError(message); }

    static void roundTrips() throws Exception {
        for (String file : Arrays.asList("examples/weather.omn","examples/weather.ttl")) {
            OWLOntologyManager m = manager();
            OWLOntology o = m.loadOntologyFromOntologyDocument(new File(file));
            require(m.getOntologyFormat(o) instanceof ModalFormats.Format,"Modal parser selected for " + file);
            Expressions exp = new Expressions(o);
            require(exp.parse("possibly possibly Storm").equals(possible(possible(cls("Storm")))),"nested unary syntax");
            OWLClassExpression e = exp.parse("necessarily (WeatherEvent and possibly Storm)");
            require(exp.parse(exp.render(e)).equals(e),"editor round trip");
            require(exp.parse("possibly Storm and WeatherEvent").equals(df.getOWLObjectIntersectionOf(possible(cls("Storm")),cls("WeatherEvent"))),"unary precedence");
            m.addAxiom(o,df.getOWLSubClassOfAxiom(cls("Outlook"),e));
            m.addAxiom(o,df.getOWLAnnotationAssertionAxiom(df.getRDFSLabel(),cls("Outlook").getIRI(),df.getOWLLiteral("possibly Storm")));
            for (OWLDocumentFormat format : Arrays.asList(new ModalFormats.Format(ModalFormats.Kind.TURTLE),
                    new ManchesterSyntaxDocumentFormat(),new RDFXMLDocumentFormat(),new TurtleDocumentFormat())) {
                boolean manchester = format instanceof ManchesterSyntaxDocumentFormat;
                StringDocumentTarget out = new StringDocumentTarget();
                m.saveOntology(o,format,out);
                String text = out.toString();
                require(text.contains(manchester ? "possibly" : "possibilityOf"),"missing operator: "+text);
                require(text.contains(manchester ? "necessarily" : "necessityOf"),"missing box: "+text);
                require(!text.contains("ModalOWLPossibilityMarker"),"private property leaked: "+text);
                OWLOntology again = manager().loadOntologyFromOntologyDocument(new StringDocumentSource(text));
                require(again.getLogicalAxioms().equals(o.getLogicalAxioms()),"logical round trip: "+format+"\n"+text+"\n"+again.getLogicalAxioms());
                require(again.containsAxiom(df.getOWLAnnotationAssertionAxiom(df.getRDFSLabel(),cls("Outlook").getIRI(),df.getOWLLiteral("possibly Storm"))),"literal changed");
            }
        }
    }

    static void galleryRoundTrips() throws Exception {
        OWLOntologyManager m = manager();
        OWLOntology o = m.loadOntologyFromOntologyDocument(new File("examples/gallery.omn"));
        Set<OWLAxiom> original = o.getAxioms();
        Expressions e = new Expressions(o);
        OWLNamedIndividual work = e.getOWLIndividual("Sunrise");
        OWLAxiom serial = df.getOWLDataPropertyAssertionAxiom(e.getOWLDataProperty("serial"),work,"2025-9");
        require(o.containsAxiom(serial) && o.getLogicalAxioms().stream().filter(OWLAxiom::isAnnotated).count() == 4,
            "gallery source annotations and serial number");
        // A document can contain the annotated inverse and serial number
        // before the first modal expression is added in the editor.
        OWLAxiom inverse = o.getAxioms(AxiomType.INVERSE_OBJECT_PROPERTIES).iterator().next();
        OWLOntology plain = m.createOntology(Set.of(inverse,serial));
        StringDocumentTarget turtle = new StringDocumentTarget();
        m.saveOntology(plain,new TurtleDocumentFormat(),turtle);
        OWLOntology plainCopy = manager().loadOntologyFromOntologyDocument(new StringDocumentSource(turtle.toString()));
        require(plainCopy.containsAxiom(inverse) && plainCopy.containsAxiom(serial),"annotated inverse before modal edits");
        for (OWLDocumentFormat format : List.of(new ManchesterSyntaxDocumentFormat(),
                new TurtleDocumentFormat(),new RDFXMLDocumentFormat())) {
            format.asPrefixOWLOntologyFormat().setDefaultPrefix("https://example.org/gallery#");
            StringDocumentTarget out = new StringDocumentTarget();
            m.saveOntology(o,format,out);
            require(o.getAxioms().equals(original),"saving changed the live ontology");
            Set<OWLAxiom> expected = new HashSet<>(o.getLogicalAxioms());
            // RDF triples point in the named property's direction.
            if (!(format instanceof ManchesterSyntaxDocumentFormat)) {
                for (var a : o.getAxioms(AxiomType.OBJECT_PROPERTY_ASSERTION)) {
                    expected.remove(a);
                    expected.add(a.getSimplified().getAnnotatedAxiom(a.getAnnotations()));
                }
            }
            OWLOntology copy = manager().loadOntologyFromOntologyDocument(new StringDocumentSource(out.toString()));
            require(copy.containsAxiom(serial),"inverse axiom annotation consumed an unrelated fact in " + format);
            require(copy.getLogicalAxioms().equals(expected) && copy.getAnnotations().equals(o.getAnnotations())
                && copy.getObjectPropertiesInSignature().equals(o.getObjectPropertiesInSignature()),
                "gallery axioms or annotations changed in " + format + "\n" + out);
        }
    }

    static void hierarchyAndChanges(OWLReasonerFactory factory) throws Exception {
        OWLOntologyManager m = manager();
        OWLOntology o = m.loadOntologyFromOntologyDocument(new File("examples/weather.ttl"));
        OWLReasoner r = factory.createReasoner(o);
        OWLClass forecastedStorm = cls("ForecastedStorm"), weatherEvent = cls("WeatherEvent");
        OWLClass possibleWeatherEvent = cls("PossibleWeatherEvent");
        OWLAxiom now = df.getOWLSubClassOfAxiom(forecastedStorm,weatherEvent);
        try {
            require(r.isConsistent() && !r.isEntailed(now),"a forecasted storm need not be an actual weather event");
            require(!r.isPrecomputed(InferenceType.CLASS_HIERARCHY),"Boolean query computed a full hierarchy");
            require(r.isEntailed(Set.of(df.getOWLSubClassOfAxiom(forecastedStorm,possible(weatherEvent)),
                df.getOWLSubClassOfAxiom(forecastedStorm,possibleWeatherEvent))),"batched modal entailment");
            require(r.getSuperClasses(forecastedStorm,true).containsEntity(possibleWeatherEvent),"direct superclass");
            require(r.isPrecomputed(InferenceType.CLASS_HIERARCHY),"hierarchy was not cached");
            require(!r.getSuperClasses(forecastedStorm,true).containsEntity(df.getOWLThing()),"transitive reduction");
            require(r.getSubClasses(possibleWeatherEvent,true).containsEntity(forecastedStorm),"direct subclass");
            m.addAxiom(o,now);
            require(!r.isEntailed(now),"buffered edits");
            r.flush();
            require(!r.isPrecomputed(InferenceType.CLASS_HIERARCHY),"stale hierarchy after flush");
            require(r.isEntailed(now),"edit visible after flush");
            OWLClass other = cls("Other");
            m.addAxiom(o,df.getOWLEquivalentClassesAxiom(other,forecastedStorm));
            m.addAxiom(o,df.getOWLSubClassOfAxiom(cls("Never"),df.getOWLNothing()));
            r.flush();
            require(r.getEquivalentClasses(forecastedStorm).contains(other),"equivalence");
            require(r.getUnsatisfiableClasses().contains(cls("Never")),"unsatisfiable class");
        } finally { r.dispose(); }
    }

    static void indexedHierarchy(OWLReasonerFactory factory) throws Exception {
        OWLOntologyManager m = manager();
        OWLOntology o = m.createOntology();
        OWLClass a = cls("A"), b = cls("B"), c = cls("C"), d = cls("D"), alias = cls("Alias");
        m.addAxioms(o,Set.of(df.getOWLSubClassOfAxiom(a,b),df.getOWLSubClassOfAxiom(a,c),
            df.getOWLSubClassOfAxiom(b,d),df.getOWLSubClassOfAxiom(c,d),
            df.getOWLEquivalentClassesAxiom(b,alias,cls("Alias2"))));
        // Mix sparse leaf rows with a dense row for a common superclass.
        for (int i = 0; i < 160; i++) m.addAxiom(o,df.getOWLSubClassOfAxiom(cls("Leaf"+i),a));
        OWLReasoner r = factory.createNonBufferingReasoner(o);
        try {
            Set<OWLClass> middle = Set.of(b,c,alias,cls("Alias2"));
            require(r.getSuperClasses(a,true).getFlattened().equals(middle),"direct parents of diamond");
            require(r.getSubClasses(d,true).getFlattened().equals(middle),"direct children of diamond");
            require(r.getSubClasses(d,false).getFlattened().size()==166,"dense descendant index");
            require(r.getSuperClasses(df.getOWLObjectIntersectionOf(b,c),true).getFlattened().equals(middle),
                "anonymous direct parents");
            require(r.getEquivalentClasses(df.getOWLObjectIntersectionOf(b,alias)).getEntities()
                .equals(Set.of(b,alias,cls("Alias2"))),"anonymous equivalent group");
            m.addAxiom(o,df.getOWLSubClassOfAxiom(a,df.getOWLNothing()));
            require(!r.isSatisfiable(a) && r.getBottomClassNode().contains(cls("Leaf20")),"bottom closure");
            m.addAxiom(o,df.getOWLSubClassOfAxiom(df.getOWLThing(),a));
            require(!r.isConsistent(),"cached consistency after nonbuffered change");
            try {
                r.isEntailed(df.getOWLSubClassOfAxiom(a,b));
                throw new AssertionError("inconsistent entailment did not throw");
            } catch (InconsistentOntologyException expected) { /* OWLAPI contract */ }
        } finally { r.dispose(); }
    }

    static void dataKey(OWLReasonerFactory factory) throws Exception {
        OWLOntologyManager m = manager();
        OWLOntology o = m.createOntology();
        OWLNamedIndividual a = df.getOWLNamedIndividual(IRI.create(BASE+"a")), b = df.getOWLNamedIndividual(IRI.create(BASE+"b"));
        OWLClass c = cls("C"), d = cls("D");
        OWLDataProperty value = df.getOWLDataProperty(IRI.create(BASE+"value"));
        OWLObjectProperty r = df.getOWLObjectProperty(IRI.create(BASE+"role"));
        OWLDatatype integer = df.getOWLDatatype(IRI.create(Namespaces.XSD.toString()+"integer"));
        OWLDatatype decimal = df.getOWLDatatype(IRI.create(Namespaces.XSD.toString()+"decimal"));
        OWLDatatype seven = df.getOWLDatatype(IRI.create(BASE+"Seven"));
        m.addAxioms(o,new HashSet<>(Arrays.asList(
            df.getOWLDatatypeDefinitionAxiom(seven,df.getOWLDataOneOf(df.getOWLLiteral("7",integer))),
            df.getOWLDataPropertyRangeAxiom(value,seven),
            df.getOWLDataPropertyAssertionAxiom(value,a,df.getOWLLiteral("007",integer)),
            df.getOWLDataPropertyAssertionAxiom(value,b,df.getOWLLiteral("7.0",decimal)),
            df.getOWLHasKeyAxiom(d,value),df.getOWLClassAssertionAxiom(possible(c),a),
            df.getOWLSubClassOfAxiom(c,d),df.getOWLSubClassOfAxiom(c,
                df.getOWLObjectSomeValuesFrom(r,df.getOWLObjectIntersectionOf(df.getOWLObjectOneOf(b),d))),
            df.getOWLDifferentIndividualsAxiom(a,b))));
        OWLReasoner reasoner = factory.createNonBufferingReasoner(o);
        try {
            require(reasoner.isConsistent(),"actual key values need not hold at the C witness");
            m.addAxioms(o,Set.of(
                df.getOWLSubClassOfAxiom(df.getOWLObjectOneOf(a),df.getOWLDataHasValue(value,df.getOWLLiteral("007",integer))),
                df.getOWLSubClassOfAxiom(df.getOWLObjectOneOf(b),df.getOWLDataHasValue(value,df.getOWLLiteral("7.0",decimal)))));
            require(!reasoner.isConsistent(),"cross-world key and canonical literal values");
            m.removeAxiom(o,df.getOWLDifferentIndividualsAxiom(a,b));
            require(reasoner.isConsistent(),"nonbuffering edit");
        } finally { reasoner.dispose(); }
    }

    static void importsAndNegation() throws Exception {
        OWLOntologyManager m = manager();
        IRI imported = IRI.create("https://example.org/weather");
        m.getIRIMappers().add(new SimpleIRIMapper(imported,IRI.create(new File("examples/weather.ttl"))));
        String text = "Prefix: : <"+BASE+">\nOntology: <urn:test:root>\nImport: <"+imported+">\n"
            +"Class: :Prediction\n SubClassOf: possibly :Storm\n";
        OWLOntology o = m.loadOntologyFromOntologyDocument(new StringDocumentSource(text));
        OWLReasoner r = new ReasonerInfo.Factory().createNonBufferingReasoner(o);
        try {
            require(r.getSuperClasses(cls("Prediction"),false).containsEntity(cls("PossibleWeatherEvent")),"modal import closure");
            m.addAxiom(o,df.getOWLSubClassOfAxiom(cls("ForecastedStorm"),df.getOWLObjectComplementOf(cls("Storm"))));
            require(r.isConsistent() && r.isSatisfiable(cls("ForecastedStorm")),"negation under DL");
            require(!r.isSatisfiable(df.getOWLObjectIntersectionOf(cls("ForecastedStorm"),necessary(cls("Storm")))),
                "imported forecast excludes necessary storms");
        } finally { r.dispose(); }
    }
    static void profileRestrictions() throws Exception {
        OWLOntologyManager m = manager();
        OWLOntology o = m.createOntology();
        OWLObjectProperty r = df.getOWLObjectProperty(IRI.create(BASE+"r"));
        OWLObjectProperty s = df.getOWLObjectProperty(IRI.create(BASE+"s"));
        OWLObjectProperty t = df.getOWLObjectProperty(IRI.create(BASE+"t"));
        OWLClassExpression body = possible(cls("WeatherEvent"));
        m.addAxiom(o,df.getOWLSubPropertyChainOfAxiom(Arrays.asList(r,s),t));
        m.addAxiom(o,df.getOWLObjectPropertyRangeAxiom(t,body));
        OWLReasoner reasoner = new ReasonerInfo.Factory().createNonBufferingReasoner(o);
        try {
            require(reasoner.isConsistent(),"OWL 2 DL permits a chain without a matching last range");
            OWLClassExpression incoming = df.getOWLObjectSomeValuesFrom(s.getInverseProperty(),
                df.getOWLObjectSomeValuesFrom(r.getInverseProperty(),df.getOWLThing()));
            require(reasoner.isEntailed(df.getOWLSubClassOfAxiom(incoming,body)),"range on chain endpoints");
            require(!reasoner.isEntailed(df.getOWLSubClassOfAxiom(
                df.getOWLObjectSomeValuesFrom(s.getInverseProperty(),df.getOWLThing()),body)),
                "no spurious range on the last property");
            m.addAxiom(o,df.getOWLObjectPropertyRangeAxiom(s,body));
            require(reasoner.isConsistent(),"structurally matching modal range");
        } finally { reasoner.dispose(); }
        String bad = "@prefix owl: <"+Namespaces.OWL.toString()+"> . [] owl:possibilityOf <urn:A>, <urn:B> .";
        try { m.loadOntologyFromOntologyDocument(new StringDocumentSource(bad)); throw new AssertionError("Two operands accepted"); }
        catch (OWLRuntimeException expected) { require(expected.getMessage().contains("operand"),expected.toString()); }
    }

    static String rejected(OWLAxiom... axioms) {
        try { new Compiler(Arrays.asList(axioms),List.of()); }
        catch (ProfileViolation e) { return e.getMessage(); }
        throw new AssertionError("Expected a profile violation for " + Arrays.toString(axioms));
    }

    static void profileMessages() {
        OWLClass storm = cls("Storm"), other = df.getOWLClass(IRI.create("https://elsewhere.org/#Storm"));
        OWLObjectProperty r = df.getOWLObjectProperty(IRI.create(BASE+"r"));
        String message = rejected(df.getOWLTransitiveObjectPropertyAxiom(r),
            df.getOWLSubClassOfAxiom(storm,necessary(df.getOWLObjectExactCardinality(1,r,other))));
        require(message.contains(storm.getIRI().toQuotedString()) && message.contains(other.getIRI().toQuotedString()),message);
        require(message.contains("necessarily") && message.contains("simple object property")
            && !message.contains("ModalOWLPossibilityMarker"),message);
        OWLDatatype x = df.getOWLDatatype(IRI.create(BASE+"X")), y = df.getOWLDatatype(IRI.create(BASE+"Y"));
        require(rejected(df.getOWLDatatypeDefinitionAxiom(x,y),df.getOWLDatatypeDefinitionAxiom(y,x))
            .contains("acyclic"),"datatype cycle");
        require(rejected(df.getOWLDatatypeDefinitionAxiom(x,df.getIntegerOWLDatatype()),
            df.getOWLDatatypeDefinitionAxiom(x,df.getBooleanOWLDatatype())).contains("multiple definitions"),"duplicate definitions");
        OWLDataProperty top = df.getOWLTopDataProperty();
        message = rejected(df.getOWLSubClassOfAxiom(storm,df.getOWLDataSomeValuesFrom(top,df.getIntegerOWLDatatype())));
        require(message.contains("owl:topDataProperty") && message.contains("only as a superproperty"),message);
        new Compiler(List.of(df.getOWLSubDataPropertyOfAxiom(df.getOWLDataProperty(IRI.create(BASE+"d")),top)),List.of());
    }

    // Alternating unit and chain dependencies (Hoehndorf, section 8.4).
    // A check that looks only for cycles of chain comparisons misses this.
    static void regularity() {
        OWLObjectProperty a = df.getOWLObjectProperty(IRI.create(BASE+"word"));
        OWLObjectProperty b = df.getOWLObjectProperty(IRI.create(BASE+"other"));
        OWLObjectProperty c = df.getOWLObjectProperty(IRI.create(BASE+"link"));
        OWLObjectProperty d = df.getOWLObjectProperty(IRI.create(BASE+"end"));
        OWLObjectProperty p = df.getOWLObjectProperty(IRI.create(BASE+"inside"));
        OWLObjectProperty q = df.getOWLObjectProperty(IRI.create(BASE+"outside"));
        String error = rejected(df.getOWLSubObjectPropertyOfAxiom(p,a),df.getOWLSubObjectPropertyOfAxiom(q,b),
            df.getOWLSubPropertyChainOfAxiom(List.of(c,b,c),p),df.getOWLSubPropertyChainOfAxiom(List.of(a,d),q));
        require(error.contains("invalid cycle"),error);
        new Compiler(List.of(df.getOWLSubPropertyChainOfAxiom(List.of(c,a),a),
            df.getOWLSubPropertyChainOfAxiom(List.of(a,d),a)),List.of());
    }

    static String cliRejection(String... args) throws Exception {
        List<String> command = new ArrayList<>(List.of(Path.of(System.getProperty("java.home"),"bin","java").toString(),
            "-Dlogback.configurationFile=modalowl-cli-log.xml","-cp",System.getProperty("java.class.path"),Cli.class.getName()));
        command.addAll(Arrays.asList(args));
        Process child = new ProcessBuilder(command).start();
        String error = new String(child.getErrorStream().readAllBytes(),StandardCharsets.UTF_8);
        require(child.waitFor() == 1 && child.getInputStream().read() == -1,"unexpected profile exit or output");
        require(!error.contains("Exception") && !error.contains("\tat ") && !error.contains("ModalOWLPossibilityMarker"),error);
        return error;
    }

    static void cliProfileMessages() throws Exception {
        Path file = Files.createTempFile("modalowl-profile",".ttl");
        try {
            String base = Files.readString(Path.of("examples/weather.ttl"))
                + "\n:part a owl:ObjectProperty, owl:TransitiveProperty .\n";
            Files.writeString(file,base + ":Storm rdfs:subClassOf [ owl:necessityOf [ a owl:Restriction ;"
                + " owl:onProperty :part ; owl:minCardinality 2 ] ] .\n");
            String message = cliRejection("classify",file.toString());
            require(message.startsWith("Error: Ontology outside the Modal DL profile.")
                && message.contains("Axiom: Storm SubClassOf necessarily")
                && message.contains("requires a simple object property"),message);
            Files.writeString(file,base);
            message = cliRejection("subclass",file.toString(),"Storm","necessarily (part min 2)");
            require(message.startsWith("Error: Query outside the Modal DL profile.")
                && message.contains("Expression: necessarily") && !message.contains("SubClassOf"),message);
            Files.writeString(file,Files.readString(Path.of("examples/weather.ttl"))
                .replace("owl:possibilityOf :Storm","owl:possibilityOf :Storm, :WeatherEvent"));
            message = cliRejection("classify",file.toString());
            require(message.contains("owl:possibilityOf requires exactly one operand. Found 2.")
                && !message.contains("outside the Modal DL profile"),message);
            message = cliRejection("satisfiable","examples/weather.omn","necessarily Missing");
            require(message.contains("position 13") && message.contains("necessarily Missing"),message);
        } finally { Files.deleteIfExists(file); }
    }

    public static void main(String[] args) throws Exception {
        TurtleExportTest.run();
        S5Test.run();
        PresenceTest.dl();
        ExhaustiveS5Test.run();
        PropertyTest.run();
        AnonymousTest.run();
        ElTest.run();
        for (OWLReasonerFactory factory : List.of(ModalOWL.elReasonerFactory(),ModalOWL.dlReasonerFactory())) {
            PresenceTest.run(factory);
            PointedTest.run(factory);
            hierarchyAndChanges(factory);
            indexedHierarchy(factory);
            dataKey(factory);
        }
        roundTrips();
        galleryRoundTrips();
        importsAndNegation();
        profileRestrictions();
        regularity();
        profileMessages();
        cliProfileMessages();
        System.out.println("EL/S4 and DL/S5 reasoning, modal syntax, round trips, OWLAPI queries, edits, imports and profile checks passed.");
    }
}
