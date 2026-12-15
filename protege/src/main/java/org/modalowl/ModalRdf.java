package org.modalowl;

import java.io.*;
import java.util.*;
import org.semanticweb.owlapi.vocab.Namespaces;
import org.eclipse.rdf4j.model.*;
import org.eclipse.rdf4j.model.impl.*;
import org.eclipse.rdf4j.rio.*;
import org.eclipse.rdf4j.rio.helpers.StatementCollector;
import org.eclipse.rdf4j.rio.helpers.XMLParserSettings;
import org.eclipse.rdf4j.rio.rdfxml.*;
import org.eclipse.rdf4j.rio.turtle.*;
import org.semanticweb.owlapi.model.OWLHasKeyAxiom;
import org.semanticweb.owlapi.model.OWLEquivalentObjectPropertiesAxiom;
import org.semanticweb.owlapi.model.OWLObjectProperty;
import org.semanticweb.owlapi.model.OWLOntology;
import org.semanticweb.owlapi.model.OWLPropertyExpression;
import org.semanticweb.owlapi.model.OWLRuntimeException;

final class ModalRdf {
    private static final ValueFactory VF = SimpleValueFactory.getInstance();
    static final IRI POSSIBLE = owl("possibilityOf"), NECESSARY = owl("necessityOf");
    private static final IRI ON = owl("onProperty"),
        SOME = owl("someValuesFrom"), ONLY = owl("allValuesFrom"), CLASS = owl("Class"), RESTRICTION = owl("Restriction"),
        ROLE = VF.createIRI(Compiler.MODAL_ROLE.toString()), TYPE = VF.createIRI(Namespaces.RDF.toString() + "type");
    private static final IRI FIRST = VF.createIRI(Namespaces.RDF+"first"), REST = VF.createIRI(Namespaces.RDF+"rest");
    private static final List<IRI> OTHER_CONSTRUCTORS = Arrays.asList(ON, SOME, ONLY, owl("onClass"),
        owl("complementOf"), owl("intersectionOf"), owl("unionOf"), owl("oneOf"), owl("hasSelf"), owl("hasValue"),
        owl("cardinality"), owl("minCardinality"), owl("maxCardinality"), owl("qualifiedCardinality"),
        owl("minQualifiedCardinality"), owl("maxQualifiedCardinality"), owl("onDataRange"), owl("onProperties"));
    private static final Set<IRI> OPERANDS = Set.of(POSSIBLE,NECESSARY,SOME,ONLY,owl("onClass"),
        owl("complementOf"),owl("intersectionOf"),owl("unionOf"),FIRST,REST);
    private static IRI owl(String s) { return VF.createIRI(Namespaces.OWL.toString() + s); }
    final Model graph = new LinkedHashModel();
    final Map<String,String> prefixes = new LinkedHashMap<>();
    private final Map<IRI,IRI> inverseAliases = new HashMap<>();

    RDFParser parser(boolean xml) {
        RDFParser parser = xml ? new RDFXMLParser() : new TurtleParser();
        parser.setRDFHandler(new StatementCollector(graph,prefixes));
        if (xml) {
            parser.set(XMLParserSettings.LOAD_EXTERNAL_DTD,false);
            parser.set(XMLParserSettings.EXTERNAL_GENERAL_ENTITIES,false);
            parser.set(XMLParserSettings.EXTERNAL_PARAMETER_ENTITIES,false);
        }
        return parser;
    }

    boolean decode() {
        List<Statement> terms = new ArrayList<>(graph.filter(null,POSSIBLE,null));
        terms.addAll(graph.filter(null,NECESSARY,null));
        if (graph.contains(null,ON,ROLE))
            throw new OWLRuntimeException("Reserved Modal OWL implementation property in input");
        decodeInverseKeys();
        // The same loss can occur before the first modal edit or after
        // removal of the final operator. Keep this check ahead of fallback.
        decodeAnnotatedInverses();
        if (terms.isEmpty()) return !inverseAliases.isEmpty();
        Set<Resource> checked = new HashSet<>();
        for (Statement t : terms) {
            Resource node = t.getSubject();
            String operator = "owl:" + t.getPredicate().getLocalName();
            int count = graph.filter(node,t.getPredicate(),null).size();
            if (count != 1)
                throw new OWLRuntimeException(operator + " requires exactly one operand. Found " + count
                    + ".\nSuggestion: Use a separate anonymous class for each modal expression.");
            if (!(node instanceof BNode) || !classOperand(t.getObject()) || graph.contains(node,TYPE,RESTRICTION)
                || graph.contains(node,t.getPredicate().equals(POSSIBLE) ? NECESSARY : POSSIBLE,null)
                || OTHER_CONSTRUCTORS.stream().anyMatch(p -> graph.contains(node,p,null)))
                throw new OWLRuntimeException(operator + " requires an anonymous class with one class operand."
                    + "\nSuggestion: Use a blank node with no other class constructor, as in [ " + operator + " :Storm ].");
            checkAcyclic(node,new HashSet<>(),checked);
        }
        for (Statement t : terms) {
            Resource node = t.getSubject();
            graph.remove(t);
            graph.remove(node,TYPE,CLASS);
            graph.add(node,TYPE,RESTRICTION);
            graph.add(node,ON,ROLE);
            graph.add(node,t.getPredicate().equals(POSSIBLE) ? SOME : ONLY,t.getObject());
        }
        graph.add(ROLE,TYPE,owl("ObjectProperty"));
        return true;
    }

    private IRI inverseAlias(IRI role) {
        IRI alias = inverseAliases.computeIfAbsent(role,r -> VF.createIRI("urn:uuid:" + UUID.randomUUID()));
        graph.add(alias,TYPE,owl("ObjectProperty"));
        return alias;
    }

    // OWLAPI 4 loses annotations on owl:inverseOf and can also drop an
    // unrelated assertion while consuming that reification. Parse P inverse Q
    // as P equivalent to an alias for inverse(Q), including its annotations.
    private void decodeAnnotatedInverses() {
        IRI inverse = owl("inverseOf"), equivalent = owl("equivalentProperty");
        IRI source = owl("annotatedSource"), property = owl("annotatedProperty"), target = owl("annotatedTarget");
        Set<Statement> originals = new HashSet<>();
        for (Resource ax : new ArrayList<>(graph.filter(null,property,inverse).subjects())) {
            Set<Value> subjects = graph.filter(ax,source,null).objects(), objects = graph.filter(ax,target,null).objects();
            if (subjects.size() != 1 || objects.size() != 1) throw new OWLRuntimeException("Invalid inverse property annotation.");
            Value left = subjects.iterator().next(), right = objects.iterator().next();
            if (!(left instanceof IRI) || !(right instanceof IRI)) continue;
            IRI alias = inverseAlias((IRI)right);
            originals.add(VF.createStatement((IRI)left,inverse,right));
            graph.add((IRI)left,equivalent,alias);
            graph.remove(ax,property,inverse);
            graph.add(ax,property,equivalent);
            graph.remove(ax,target,right);
            graph.add(ax,target,alias);
        }
        graph.removeAll(originals);
    }

    // OWLAPI 4 interprets inverse expressions in owl:hasKey lists as
    // property names made from blank-node IDs. Give each inverse a
    // temporary IRI, including in a reified copy of an annotated key.
    private void decodeInverseKeys() {
        Deque<Value> lists = new ArrayDeque<>(graph.filter(null,owl("hasKey"),null).objects());
        for (Resource axiom : graph.filter(null,owl("annotatedProperty"),owl("hasKey")).subjects())
            lists.addAll(graph.filter(axiom,owl("annotatedTarget"),null).objects());
        Set<Value> seen = new HashSet<>();
        while (!lists.isEmpty()) {
            Value node = lists.removeFirst();
            if (!(node instanceof Resource) || !seen.add(node)) continue;
            Resource cell = (Resource)node;
            lists.addAll(graph.filter(cell,REST,null).objects());
            for (Statement entry : new ArrayList<>(graph.filter(cell,FIRST,null))) {
                if (!(entry.getObject() instanceof BNode)) continue;
                Resource blank = (Resource)entry.getObject();
                Set<Value> roles = graph.filter(blank,owl("inverseOf"),null).objects();
                if (roles.size() != 1 || !(roles.iterator().next() instanceof IRI))
                    throw new OWLRuntimeException("Expected one inverse object property in owl:hasKey.");
                IRI role = (IRI)roles.iterator().next();
                graph.remove(entry);
                graph.add(cell,FIRST,inverseAlias(role));
                if (!graph.contains(null,null,blank)) graph.remove(blank,owl("inverseOf"),role);
            }
        }
    }

    void restoreInverses(OWLOntology o) {
        if (inverseAliases.isEmpty()) return;
        var manager = o.getOWLOntologyManager();
        var df = manager.getOWLDataFactory();
        for (Map.Entry<IRI,IRI> entry : inverseAliases.entrySet()) {
            OWLObjectProperty alias = df.getOWLObjectProperty(org.semanticweb.owlapi.model.IRI.create(entry.getValue().stringValue()));
            OWLObjectProperty role = df.getOWLObjectProperty(org.semanticweb.owlapi.model.IRI.create(entry.getKey().stringValue()));
            for (var axiom : o.getReferencingAxioms(alias)) if (axiom instanceof OWLHasKeyAxiom) {
                OWLHasKeyAxiom key = (OWLHasKeyAxiom)axiom;
                Set<OWLPropertyExpression> properties = new HashSet<>(key.getPropertyExpressions());
                properties.remove(alias);
                properties.add(role.getInverseProperty());
                manager.removeAxiom(o,key);
                manager.addAxiom(o,df.getOWLHasKeyAxiom(key.getClassExpression(),properties,key.getAnnotations()));
            } else if (axiom instanceof OWLEquivalentObjectPropertiesAxiom) {
                var properties = ((OWLEquivalentObjectPropertiesAxiom)axiom).getProperties();
                var left = properties.stream().filter(p -> !p.equals(alias)).findFirst().orElseThrow();
                manager.removeAxiom(o,axiom);
                manager.addAxiom(o,df.getOWLInverseObjectPropertiesAxiom(left,role,axiom.getAnnotations()));
            }
            manager.removeAxioms(o,o.getDeclarationAxioms(alias));
            if (o.containsEntityInSignature(alias.getIRI()))
                throw new OWLRuntimeException("Could not restore an inverse property expression.");
        }
    }

    private boolean classOperand(Value value) {
        if (value instanceof IRI) return true;
        if (!(value instanceof BNode)) return false;
        Resource node = (BNode)value;
        return graph.contains(node,POSSIBLE,null) || graph.contains(node,NECESSARY,null)
            || OTHER_CONSTRUCTORS.stream().anyMatch(p -> graph.contains(node,p,null));
    }

    // OWLAPI can replace a cyclic constructor with a synthetic error class
    // and continue. Follow only anonymous operands and their RDF list cells.
    private void checkAcyclic(Resource node, Set<Resource> path, Set<Resource> checked) {
        if (checked.contains(node)) return;
        if (!path.add(node)) throw new OWLRuntimeException("Cyclic modal class operand at " + node);
        for (Statement edge : graph.filter(node,null,null)) {
            if (OPERANDS.contains(edge.getPredicate()) && edge.getObject() instanceof BNode)
                checkAcyclic((BNode)edge.getObject(),path,checked);
        }
        path.remove(node);
        checked.add(node);
    }

    void encode() {
        for (Statement t : new ArrayList<>(graph.filter(null,ON,ROLE))) {
            Resource node = t.getSubject();
            IRI quantifier = graph.contains(node,ONLY,null) ? ONLY : SOME;
            Set<Value> fillers = graph.filter(node,quantifier,null).objects();
            if (fillers.size() != 1 || (quantifier.equals(ONLY) && graph.contains(node,SOME,null)))
                throw new OWLRuntimeException("Malformed internal modal expression: " + node);
            Value operand = fillers.iterator().next();
            graph.remove(node,quantifier,operand);
            graph.remove(t);
            graph.remove(node,TYPE,RESTRICTION);
            graph.add(node,TYPE,CLASS);
            graph.add(node,quantifier.equals(SOME) ? POSSIBLE : NECESSARY,operand);
        }
        graph.remove(ROLE,TYPE,owl("ObjectProperty"));
    }

    void write(Writer writer, boolean xml) {
        RDFWriter out = xml ? new RDFXMLWriter(writer) : new TurtleWriter(writer);
        out.startRDF();
        // OWLAPI can append a second fragment separator to the generated
        // namespace of an unnamed ontology. Turtle rejects that prefix.
        // The graph already contains absolute IRIs, so omit the bad hint.
        prefixes.forEach((prefix,iri) -> {
            if (iri.indexOf('#') == iri.lastIndexOf('#')) out.handleNamespace(prefix,iri);
        });
        graph.forEach(out::handleStatement);
        out.endRDF();
    }
}
