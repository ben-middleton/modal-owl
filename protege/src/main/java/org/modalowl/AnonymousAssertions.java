package org.modalowl;

import java.util.*;
import org.semanticweb.owlapi.model.*;
import org.semanticweb.owlapi.util.OWLObjectDuplicator;
import static org.modalowl.Compiler.DF;

/** OWL 2 DL section 11.2. Blank nodes are existential at the point and
 * scoped to one document. A tree of assertions has a single witness for
 * each node, including when several assertions constrain that witness. */
final class AnonymousAssertions {
    private AnonymousAssertions() {}

    static Collection<OWLAxiom> separate(OWLOntology root, Collection<OWLAxiom> snapshot) {
        Set<OWLOntology> parts = root.getImportsClosure();
        if (parts.size() < 2 || snapshot.stream().allMatch(a -> a.getAnonymousIndividuals().isEmpty()))
            return snapshot;
        Set<OWLAxiom> result = new HashSet<>(snapshot);
        result.removeIf(a -> !a.getAnonymousIndividuals().isEmpty());
        for (OWLOntology part : parts) {
            OWLObjectDuplicator rename = new OWLObjectDuplicator(DF) {
                private final Map<OWLAnonymousIndividual,OWLAnonymousIndividual> map = new HashMap<>();
                @Override public void visit(OWLAnonymousIndividual x) {
                    setLastObject(map.computeIfAbsent(x,k -> DF.getOWLAnonymousIndividual()));
                }
            };
            for (OWLLogicalAxiom a : part.getLogicalAxioms()) if (!a.getAnonymousIndividuals().isEmpty())
                result.add(rename.duplicateObject(a.getAxiomWithoutAnnotations()));
        }
        return result;
    }

    private static final class Vertex {
        final Set<OWLClassExpression> terms = new HashSet<>();
        final Map<Vertex,OWLObjectPropertyExpression> edges = new LinkedHashMap<>();
        Vertex parent;
        int namedEdges;
    }

    static List<OWLClassExpression> rollUp(Collection<? extends OWLAxiom> axioms) {
        Map<OWLIndividual,Vertex> vertices = new LinkedHashMap<>();
        OWLAxiom example = null;
        for (OWLAxiom axiom : axioms) {
            if (!axiom.isLogicalAxiom() || axiom.getAnonymousIndividuals().isEmpty()) continue;
            OWLAxiom a = axiom.getAxiomWithoutAnnotations();
            if (a.getAnonymousIndividuals().isEmpty()) continue;
            for (OWLClassExpression term : a.getNestedClassExpressions())
                if (!term.getAnonymousIndividuals().isEmpty())
                    throw ProfileViolation.invalid(a,"Nominals and value restrictions require named individuals.");
            if (a instanceof OWLObjectPropertyAssertionAxiom) {
                OWLObjectPropertyAssertionAxiom edge = (OWLObjectPropertyAssertionAxiom)a;
                OWLIndividual from = edge.getSubject(), to = edge.getObject();
                OWLObjectPropertyExpression role = edge.getProperty();
                if (from.isNamed()) {
                    from = edge.getObject();
                    to = edge.getSubject();
                    role = role.getInverseProperty();
                }
                Vertex v = vertices.computeIfAbsent(from,k -> new Vertex());
                if (to.isNamed()) {
                    v.terms.add(DF.getOWLObjectHasValue(role,to));
                    v.namedEdges++;
                } else {
                    Vertex u = vertices.computeIfAbsent(to,k -> new Vertex());
                    if (u == v || v.edges.put(u,role) != null) throw invalid(a);
                    u.edges.put(v,role.getInverseProperty());
                }
                example = a;
            } else if (a instanceof OWLClassAssertionAxiom) {
                OWLClassAssertionAxiom fact = (OWLClassAssertionAxiom)a;
                vertices.computeIfAbsent(fact.getIndividual(),k -> new Vertex()).terms.add(fact.getClassExpression());
            } else if (a instanceof OWLDataPropertyAssertionAxiom) {
                OWLDataPropertyAssertionAxiom fact = (OWLDataPropertyAssertionAxiom)a;
                vertices.computeIfAbsent(fact.getSubject(),k -> new Vertex()).terms.add(
                    DF.getOWLDataHasValue(fact.getProperty(),fact.getObject()));
            } else throw ProfileViolation.invalid(a,"OWL 2 DL requires named individuals in this axiom.");
        }

        List<OWLClassExpression> roots = new ArrayList<>();
        Set<Vertex> seen = new HashSet<>();
        for (Vertex root : vertices.values()) if (seen.add(root)) {
            List<Vertex> tree = new ArrayList<>();
            tree.add(root);
            boolean hasRoot = false;
            for (int i = 0; i < tree.size(); i++) {
                Vertex v = tree.get(i);
                if (v.namedEdges <= 1) hasRoot = true;
                for (Vertex child : v.edges.keySet()) if (child != v.parent) {
                    if (!seen.add(child)) throw invalid(example);
                    child.parent = v;
                    tree.add(child);
                }
            }
            if (!hasRoot) throw invalid(example);
            for (int i = tree.size()-1; i >= 0; i--) {
                Vertex v = tree.get(i);
                OWLClassExpression type = v.terms.isEmpty() ? DF.getOWLThing()
                    : v.terms.size() == 1 ? v.terms.iterator().next() : DF.getOWLObjectIntersectionOf(v.terms);
                if (v.parent == null) roots.add(type);
                else v.parent.terms.add(DF.getOWLObjectSomeValuesFrom(v.parent.edges.get(v),type));
            }
        }
        return roots;
    }

    private static ProfileViolation invalid(OWLAxiom a) {
        return ProfileViolation.invalid(a,"Anonymous property assertions must form a forest with one edge per pair."
            + " Each tree needs a node incident to at most one assertion linking it to a named individual.");
    }
}
