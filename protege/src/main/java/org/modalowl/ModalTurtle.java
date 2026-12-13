package org.modalowl;

import java.io.Writer;
import java.util.*;
import org.semanticweb.owlapi.io.*;
import org.semanticweb.owlapi.model.*;
import org.semanticweb.owlapi.rdf.model.RDFGraph;
import org.semanticweb.owlapi.rdf.turtle.renderer.TurtleRenderer;
import static org.semanticweb.owlapi.vocab.OWLRDFVocabulary.*;

/** Let OWLAPI group and indent Turtle as usual. Replace the private
 * restrictions in each entity's RDF graph before it reaches the writer. */
final class ModalTurtle extends TurtleRenderer {
    private static final RDFResourceIRI MARKER = new RDFResourceIRI(Compiler.MODAL_ROLE);
    private static final RDFResourceIRI CLASS = new RDFResourceIRI(OWL_CLASS.getIRI());
    private static final RDFResourceIRI POSSIBLE = new RDFResourceIRI(IRI.create(ModalRdf.POSSIBLE.stringValue()));
    private static final RDFResourceIRI NECESSARY = new RDFResourceIRI(IRI.create(ModalRdf.NECESSARY.stringValue()));
    private final OWLObjectProperty marker;
    private final OWLDeclarationAxiom declaration;

    ModalTurtle(OWLOntology ontology, Writer out, OWLDocumentFormat format) {
        super(ontology,out,format);
        OWLDataFactory df = ontology.getOWLOntologyManager().getOWLDataFactory();
        marker = df.getOWLObjectProperty(Compiler.MODAL_ROLE);
        declaration = df.getOWLDeclarationAxiom(marker);
    }

    @Override protected void createGraph(Set<? extends OWLObject> objects) {
        // OWLAPI builds a temporary set for each entity, then tests whether
        // it is empty before printing the section heading and entity comment.
        if (objects.contains(declaration)) objects.remove(declaration);
        super.createGraph(objects);
        Set<RDFResource> modal = new HashSet<>();
        for (RDFTriple t : graph.getAllTriples())
            if (t.getPredicate().getIRI().equals(OWL_ON_PROPERTY.getIRI()) && t.getObject().equals(MARKER))
                modal.add(t.getSubject());
        if (modal.isEmpty()) return;

        // The global triple set is unordered. Copy each subject in its
        // original predicate order, retaining OWLAPI's blank node identities.
        RDFGraph output = new RDFGraph();
        if (graph.getOntology() != null) output.setOntology(graph.getOntology());
        graph.getRootIRIs(marker).forEach(output::addRootIRIs);
        Set<RDFResource> copied = new HashSet<>();
        for (RDFTriple t : graph.getAllTriples()) {
            RDFResource subject = t.getSubject();
            if (subject.equals(MARKER) || !copied.add(subject)) continue;
            Collection<RDFTriple> triples = graph.getTriplesForSubject(subject);
            if (modal.contains(subject)) writeModal(output,subject,triples);
            else triples.forEach(output::addTriple);
        }
        graph = output;
    }

    private static void writeModal(RDFGraph output, RDFResource subject, Collection<RDFTriple> triples) {
        output.addTriple(new RDFTriple(subject,new RDFResourceIRI(RDF_TYPE.getIRI()),CLASS));
        boolean found = false;
        for (RDFTriple t : triples) {
            IRI predicate = t.getPredicate().getIRI();
            if (predicate.equals(OWL_ON_PROPERTY.getIRI()) || predicate.equals(RDF_TYPE.getIRI())) continue;
            boolean some = predicate.equals(OWL_SOME_VALUES_FROM.getIRI());
            if (!some && !predicate.equals(OWL_ALL_VALUES_FROM.getIRI())) output.addTriple(t);
            else {
                if (found) throw new OWLRuntimeException("Multiple operands on modal expression " + subject);
                output.addTriple(new RDFTriple(subject,some ? POSSIBLE : NECESSARY,t.getObject()));
                found = true;
            }
        }
        if (!found) throw new OWLRuntimeException("Missing operand on modal expression " + subject);
    }
}
