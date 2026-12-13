package org.modalowl;

import java.util.*;
import org.semanticweb.owlapi.model.*;
import static org.modalowl.Compiler.DF;
import static org.modalowl.Compiler.not;

/**
 * Keep the domain of ordinary OWL large enough to evaluate a formula on
 * an absent object. The private class present is the source owl:Thing.
 * Public tests, property endpoints and local predicates require presence.
 * Boolean and modal subexpressions range over the shared identities.
 */
final class Presence {
    final OWLClass present;
    private final Map<OWLClassExpression,OWLClassExpression> bodies = new HashMap<>();

    Presence(IRI iri, Set<OWLEntity> signature, Collection<OWLAxiom> laws) {
        present = DF.getOWLClass(iri);
        laws.add(DF.getOWLSubClassOfAxiom(DF.getOWLThing(),
            DF.getOWLObjectSomeValuesFrom(DF.getOWLTopObjectProperty(),present)));
        // Named source classes can then be used directly for classification.
        for (OWLEntity e : signature)
            if (e.isOWLClass() && !e.isBuiltIn()) laws.add(DF.getOWLSubClassOfAxiom(e.asOWLClass(),present));
    }

    private OWLClassExpression guard(OWLClassExpression c) {
        if (c.isOWLThing()) return present;
        if (!c.isAnonymous() || c instanceof OWLObjectIntersectionOf
                && ((OWLObjectIntersectionOf)c).getOperands().contains(present)) return c;
        return DF.getOWLObjectIntersectionOf(present,c);
    }

    /** At a public query, axiom or role endpoint only present objects count. */
    OWLClassExpression local(OWLClassExpression c) {
        return guard(body(c));
    }

    /** Evaluate on the outer domain, including under arbitrary nested modals. */
    private OWLClassExpression body(OWLClassExpression c) {
        OWLClassExpression known = bodies.get(c);
        if (known == null) {
            known = translate(c);
            bodies.put(c,known);
        }
        return known;
    }

    private OWLClassExpression translate(OWLClassExpression c) {
        if (!c.isAnonymous()) return c.isOWLThing() ? present : c;
        if (c instanceof OWLObjectComplementOf) return not(body(((OWLObjectComplementOf)c).getOperand()));
        if (c instanceof OWLNaryBooleanClassExpression) {
            Set<OWLClassExpression> parts = new LinkedHashSet<>();
            for (OWLClassExpression e : ((OWLNaryBooleanClassExpression)c).getOperands()) parts.add(body(e));
            return c instanceof OWLObjectIntersectionOf ? DF.getOWLObjectIntersectionOf(parts)
                : DF.getOWLObjectUnionOf(parts);
        }
        if (c instanceof OWLObjectHasValue) return body(((OWLObjectHasValue)c).asSomeValuesFrom());
        if (c instanceof OWLObjectCardinalityRestriction) {
            OWLObjectCardinalityRestriction r = (OWLObjectCardinalityRestriction)c;
            OWLClassExpression filler = local(r.getFiller());
            if (c instanceof OWLObjectMinCardinality)
                return guard(DF.getOWLObjectMinCardinality(r.getCardinality(),r.getProperty(),filler));
            if (c instanceof OWLObjectMaxCardinality)
                return guard(DF.getOWLObjectMaxCardinality(r.getCardinality(),r.getProperty(),filler));
            return guard(DF.getOWLObjectExactCardinality(r.getCardinality(),r.getProperty(),filler));
        }
        if (c instanceof OWLQuantifiedObjectRestriction) {
            OWLQuantifiedObjectRestriction r = (OWLQuantifiedObjectRestriction)c;
            OWLClassExpression f = body(r.getFiller());
            if (Compiler.modal(r.getProperty())) {
                return c instanceof OWLObjectSomeValuesFrom ? DF.getOWLObjectSomeValuesFrom(r.getProperty(),f)
                    : DF.getOWLObjectAllValuesFrom(r.getProperty(),f);
            }
            if (c instanceof OWLObjectSomeValuesFrom)
                return guard(DF.getOWLObjectSomeValuesFrom(r.getProperty(),guard(f)));
            OWLClassExpression violation = DF.getOWLObjectIntersectionOf(present,not(f));
            return guard(DF.getOWLObjectAllValuesFrom(r.getProperty(),not(violation)));
        }
        // Nominals, self and data restrictions are local predicates.
        return guard(c);
    }

    Collection<OWLAxiom> rewrite(OWLAxiom ax) {
        if (ax instanceof OWLDisjointUnionAxiom) {
            OWLDisjointUnionAxiom u = (OWLDisjointUnionAxiom)ax;
            List<OWLAxiom> result = new ArrayList<>(rewrite(u.getOWLEquivalentClassesAxiom()));
            result.addAll(rewrite(u.getOWLDisjointClassesAxiom()));
            return result;
        }
        if (ax instanceof OWLNaryClassAxiom) {
            // Retain disjoint pairs even when distinct operands such as
            // A and (not (not A)) translate to the same term.
            List<OWLClassExpression> cs = ((OWLNaryClassAxiom)ax).getClassExpressionsAsList();
            List<OWLAxiom> result = new ArrayList<>();
            for (int i = 1; i < cs.size(); i++) {
                OWLClassExpression x = local(cs.get(i));
                if (ax instanceof OWLEquivalentClassesAxiom) {
                    OWLClassExpression y = local(cs.get(0));
                    result.add(DF.getOWLSubClassOfAxiom(x,y));
                    result.add(DF.getOWLSubClassOfAxiom(y,x));
                } else for (int j = 0; j < i; j++)
                    result.add(DF.getOWLSubClassOfAxiom(x,not(local(cs.get(j)))));
            }
            return result;
        }
        return List.of(single(ax));
    }

    private OWLAxiom single(OWLAxiom ax) {
        if (ax instanceof OWLSubClassOfAxiom) {
            OWLSubClassOfAxiom s = (OWLSubClassOfAxiom)ax;
            return DF.getOWLSubClassOfAxiom(local(s.getSubClass()),local(s.getSuperClass()));
        }
        if (ax instanceof OWLClassAssertionAxiom) {
            OWLClassAssertionAxiom f = (OWLClassAssertionAxiom)ax;
            return DF.getOWLClassAssertionAxiom(local(f.getClassExpression()),f.getIndividual());
        }
        // HermiT's additional ABox does not always detect ground clashes
        // with the built-in roles. Both endpoints exist at the point.
        if (ax instanceof OWLNegativeObjectPropertyAssertionAxiom) {
            OWLNegativeObjectPropertyAssertionAxiom f = (OWLNegativeObjectPropertyAssertionAxiom)ax;
            if (f.getProperty().getNamedProperty().isOWLTopObjectProperty())
                return DF.getOWLClassAssertionAxiom(DF.getOWLNothing(),f.getSubject());
        }
        if (ax instanceof OWLObjectPropertyAssertionAxiom) {
            OWLObjectPropertyAssertionAxiom f = (OWLObjectPropertyAssertionAxiom)ax;
            if (f.getProperty().getNamedProperty().isOWLBottomObjectProperty())
                return DF.getOWLClassAssertionAxiom(DF.getOWLNothing(),f.getSubject());
        }
        if (ax instanceof OWLDataPropertyAssertionAxiom) {
            OWLDataPropertyAssertionAxiom f = (OWLDataPropertyAssertionAxiom)ax;
            if (f.getProperty().isOWLBottomDataProperty())
                return DF.getOWLClassAssertionAxiom(DF.getOWLNothing(),f.getSubject());
        }
        if (ax instanceof OWLObjectPropertyDomainAxiom || ax instanceof OWLObjectPropertyRangeAxiom
                || ax instanceof OWLDataPropertyDomainAxiom || ax instanceof OWLFunctionalObjectPropertyAxiom
                || ax instanceof OWLInverseFunctionalObjectPropertyAxiom)
            return single(((OWLSubClassOfAxiomShortCut)ax).asOWLSubClassOfAxiom());
        if (ax instanceof OWLHasKeyAxiom) {
            OWLHasKeyAxiom k = (OWLHasKeyAxiom)ax;
            return DF.getOWLHasKeyAxiom(local(k.getClassExpression()),k.getPropertyExpressions());
        }
        // All named endpoints already occur at the point. Keep positive
        // and negative assertions as the edge or its denial alone.
        // Same/different constrain global identities. Role inclusions and
        // the other role laws are preserved by restriction to present pairs.
        return ax;
    }
}
