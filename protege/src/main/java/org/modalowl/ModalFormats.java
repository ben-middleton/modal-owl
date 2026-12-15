package org.modalowl;

import java.io.*;
import java.nio.charset.StandardCharsets;
import java.util.regex.Pattern;
import java.util.*;
import org.semanticweb.owlapi.vocab.Namespaces;
import org.semanticweb.owlapi.annotations.HasPriority;
import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.formats.*;
import org.semanticweb.owlapi.io.*;
import org.semanticweb.owlapi.model.*;
import org.semanticweb.owlapi.model.parameters.OntologyCopy;
import org.semanticweb.owlapi.manchestersyntax.parser.ManchesterOWLSyntaxOntologyParser;
import org.semanticweb.owlapi.manchestersyntax.renderer.ManchesterSyntaxStorer;
import org.semanticweb.owlapi.rdf.turtle.parser.TurtleOntologyParser;
import org.semanticweb.owlapi.rdf.rdfxml.renderer.RDFXMLStorer;
import org.semanticweb.owlapi.util.*;

final class ModalFormats {
    enum Kind { MANCHESTER, TURTLE, RDFXML }
    static final class Format extends PrefixDocumentFormatImpl {
        final Kind kind;
        Format(Kind kind) { this.kind = kind; }
        public String getKey() { return "Modal OWL " + kind; }
    }
    static final class FormatFactory extends OWLDocumentFormatFactoryImpl {
        final Kind kind;
        FormatFactory(Kind k) {
            super(Collections.singletonList(k == Kind.RDFXML ? "application/rdf+xml" :
                k == Kind.TURTLE ? "text/turtle" : "text/owl-manchester"),true,new Format(k).getKey());
            kind = k;
        }
        public OWLDocumentFormat createFormat() { return new Format(kind); }
    }
    @HasPriority(0)
    static class ParserFactory extends OWLParserFactoryImpl {
        final Kind kind;
        ParserFactory(Kind k) { super(new FormatFactory(k)); kind = k; }
        public OWLParser createParser() { return new Parser(kind); }
    }
    @HasPriority(0)
    static final class StorerFactory extends OWLStorerFactoryImpl {
        final Kind kind;
        StorerFactory(Kind k) { super(new FormatFactory(k)); kind = k; }
        public OWLStorer createStorer() { return new Storer(kind); }
    }

    static void install(OWLOntologyManager manager) {
        // A second editor kit may already have inherited the desktop parsers.
        EnumSet<Kind> installed = EnumSet.noneOf(Kind.class);
        for (OWLParserFactory factory : manager.getOntologyParsers())
            if (factory instanceof ParserFactory) installed.add(((ParserFactory)factory).kind);
        for (Kind k : Kind.values()) {
            if (!installed.contains(k)) manager.getOntologyParsers().add(new ParserFactory(k));
            manager.getOntologyStorers().add(new StorerFactory(k));
        }
    }

    private static final class Parser extends AbstractOWLParser {
        final Kind kind;
        Parser(Kind kind) { this.kind = kind; }
        public OWLDocumentFormatFactory getSupportedFormat() { return new FormatFactory(kind); }

        public OWLDocumentFormat parse(OWLOntologyDocumentSource src, OWLOntology o,
                OWLOntologyLoaderConfiguration config) throws IOException {
            IRI base = src.getDocumentIRI();
            Format format = new Format(kind);
            boolean explicit = src.getFormat() instanceof Format;
            List<IRI> headers = new ArrayList<>();
            ModalRdf rdf = null;
            String text;
            OWLParser parser;
            if (kind == Kind.MANCHESTER) {
                String original;
                try (Reader reader = src.isReaderAvailable() ? src.getReader() :
                        new InputStreamReader(stream(src,config),StandardCharsets.UTF_8)) {
                    StringWriter raw = new StringWriter();
                    reader.transferTo(raw);
                    original = raw.toString();
                }
                if (!HEADER.matcher(original).lookingAt()) throw new OWLParserException("Expected a Manchester ontology");
                text = Manchester.read(original);
                boolean modal = !text.equals(original);
                text = Manchester.expandHeaders(text,headers);
                if (!modal && !explicit && headers.isEmpty()) throw new OWLParserException("No modal Manchester operators");
                if (modal) text += "\nObjectProperty: " + Manchester.ROLE + "\n";
                parser = new ManchesterOWLSyntaxOntologyParser();
            } else {
                rdf = new ModalRdf();
                try {
                    if (src.isReaderAvailable() && !src.isInputStreamAvailable()) {
                        try (Reader in = src.getReader()) { rdf.parser(kind == Kind.RDFXML).parse(in,base.toString()); }
                    } else {
                        try (InputStream in = stream(src,config)) { rdf.parser(kind == Kind.RDFXML).parse(in,base.toString()); }
                    }
                } catch (org.eclipse.rdf4j.rio.RDFParseException e) { throw new OWLParserException(e); }
                if (!rdf.decode() && !explicit) throw new OWLParserException("No modal RDF operators");
                StringWriter raw = new StringWriter();
                rdf.write(raw,false);
                text = raw.toString();
                parser = new TurtleOntologyParser();
            }
            // Once this syntax is recognized, report errors instead of allowing
            // an ordinary parser to retry and discard the modal constructor.
            try {
                OWLDocumentFormat parsed = parser.parse(new StringDocumentSource(text,base),o,config);
                if (!headers.isEmpty()) Manchester.restoreHeaders(o,headers);
                if (rdf != null) rdf.restoreInverses(o);
                OWLOntologyLoaderMetaData meta = parsed.getOntologyLoaderMetaData();
                if (meta instanceof RDFParserMetaData && !((RDFParserMetaData)meta).getUnparsedTriples().isEmpty())
                    throw new OWLRuntimeException("Unparsed modal RDF triples: " + ((RDFParserMetaData)meta).getUnparsedTriples());
                if (parsed.isPrefixOWLOntologyFormat()) format.copyPrefixesFrom(parsed.asPrefixOWLOntologyFormat());
                return format;
            } catch (OWLParserException e) { throw new OWLRuntimeException("Invalid modal ontology at " + base,e); }
        }

        private static final Pattern HEADER = Pattern.compile("\\s*(?:#[^\\n]*\\n\\s*)*(?:Prefix|Ontology|Class):");
        private InputStream stream(OWLOntologyDocumentSource src, OWLOntologyLoaderConfiguration config) throws IOException {
            return src.isInputStreamAvailable() ? src.getInputStream() : getInputStream(src.getDocumentIRI(),config,"*/*");
        }
    }

    private static final class Storer extends AbstractOWLStorer {
        final Kind kind;
        Storer(Kind kind) { this.kind = kind; }
        private AbstractOWLStorer standard() {
            switch (kind) {
                case MANCHESTER: return new ManchesterSyntaxStorer();
                case TURTLE: return new org.semanticweb.owlapi.rdf.turtle.renderer.TurtleStorer();
                default: return new RDFXMLStorer();
            }
        }
        public boolean canStoreOntology(OWLDocumentFormat f) {
            if (f instanceof Format) return ((Format)f).kind == kind;
            // Protégé can retain the Rio format when the first modal axiom
            // is added to an ordinary Turtle file.
            if (kind == Kind.TURTLE && f instanceof RioTurtleDocumentFormat) return true;
            return standard().canStoreOntology(f);
        }

        // OWLAPI 4 omits annotations on two Manchester frame sections and
        // drops them when reversing an inverse assertion for RDF. Only copy
        // affected ontologies. Never edit the live model during a save.
        private OWLOntology forRenderer(OWLOntology o) throws OWLOntologyCreationException {
            Set<OWLAxiom> skip = new HashSet<>();
            if (kind == Kind.MANCHESTER) {
                for (var ax : o.getAxioms(AxiomType.DISJOINT_UNION)) if (ax.isAnnotated()) skip.add(ax);
                for (var ax : o.getAxioms(AxiomType.INVERSE_OBJECT_PROPERTIES)) if (ax.isAnnotated()) skip.add(ax);
            } else {
                for (var ax : o.getAxioms(AxiomType.OBJECT_PROPERTY_ASSERTION))
                    if (ax.isAnnotated() && ax.getProperty().isAnonymous()) skip.add(ax);
            }
            if (skip.isEmpty()) return o;
            OWLOntologyManager manager = OWLManager.createOWLOntologyManager();
            OWLOntology copy = manager.copyOntology(o,OntologyCopy.SHALLOW);
            manager.setOntologyDocumentIRI(copy,o.getOWLOntologyManager().getOntologyDocumentIRI(o));
            manager.removeAxioms(copy,skip);
            for (OWLAxiom ax : skip) {
                if (ax instanceof OWLObjectPropertyAssertionAxiom) {
                    var forward = ((OWLObjectPropertyAssertionAxiom)ax).getSimplified();
                    manager.addAxiom(copy,forward.getAnnotatedAxiom(ax.getAnnotations()));
                } else {
                    // Manchester.generalAxioms writes these sections separately.
                    // Keep declarations for names used only in those sections.
                    for (OWLEntity e : ax.getSignature())
                        if (!e.isBuiltIn() && !copy.containsEntityInSignature(e))
                            manager.addAxiom(copy,manager.getOWLDataFactory().getOWLDeclarationAxiom(e));
                }
            }
            return copy;
        }

        protected void storeOntology(OWLOntology o, Writer out, OWLDocumentFormat format)
                throws OWLOntologyStorageException {
            try {
                OWLOntology render = forRenderer(o);
                if (render == o && !(format instanceof Format) && !o.containsObjectPropertyInSignature(Compiler.MODAL_ROLE)
                        && !(kind == Kind.MANCHESTER && (!o.getGeneralClassAxioms().isEmpty()
                        || o.getAxioms(AxiomType.HAS_KEY).stream().anyMatch(k -> k.getClassExpression().isAnonymous())))) {
                    standard().storeOntology(o,new WriterDocumentTarget(out),format);
                    return;
                }
                if (kind == Kind.TURTLE) {
                    new ModalTurtle(render,out,format).render();
                    return;
                }
                PrefixDocumentFormat f = format.asPrefixOWLOntologyFormat();
                StringDocumentTarget target = new StringDocumentTarget();
                if (kind == Kind.MANCHESTER) {
                    ManchesterSyntaxDocumentFormat mf = new ManchesterSyntaxDocumentFormat();
                    mf.copyPrefixesFrom(f);
                    mf.setPrefix("owl:", Namespaces.OWL.toString());
                    new ManchesterSyntaxStorer().storeOntology(render,target,mf);
                    Set<String> names = new HashSet<>();
                    names.add(Manchester.ROLE);
                    mf.getPrefixName2PrefixMap().forEach((p,ns) -> {
                        String iri = Compiler.MODAL_ROLE.toString();
                        if (iri.startsWith(ns)) names.add(p + iri.substring(ns.length()));
                    });
                    out.write(Manchester.write(target.toString(),names));
                    out.write(Manchester.generalAxioms(o,mf));
                } else {
                    RDFXMLDocumentFormat rf = new RDFXMLDocumentFormat();
                    rf.copyPrefixesFrom(f);
                    new RDFXMLStorer().storeOntology(render,target,rf);
                    ModalRdf rdf = new ModalRdf();
                    rdf.parser(true).parse(new StringReader(target.toString()),
                        o.getOWLOntologyManager().getOntologyDocumentIRI(o).toString());
                    rdf.encode();
                    rdf.write(out,true);
                }
                out.flush();
            } catch (IOException | OWLOntologyCreationException e) { throw new OWLOntologyStorageException(e); }
        }
    }
}
