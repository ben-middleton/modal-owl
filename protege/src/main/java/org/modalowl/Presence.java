package org.modalowl;

import java.util.*;
import org.semanticweb.owlapi.model.*;
import static org.modalowl.Compiler.DF;
import static org.modalowl.Compiler.not;

/**
 * Relativize the source language to a nonempty local domain. Ordinary OWL
 * gives each name a permanent identity slot. A slot represents an object
 * here only if it belongs to the private class present. The source signature
 * and profile are checked before this translation.
 */
final class Presence {
    final OWLClass present;
    private final Map<OWLClassExpression,OWLClassExpression> bodies = new HashMap<>();

    Presence(IRI iri, Set<OWLEntity> signature, Collection<OWLAxiom> laws) {
        present = iri == null ? DF.getOWLThing() : DF.getOWLClass(iri);
        if (present.isOWLThing()) return;
        laws.add(DF.getOWLSubClassOfAxiom(DF.getOWLThing(),
            DF.getOWLObjectSomeValuesFrom(DF.getOWLTopObjectProperty(),present)));
        // Named source classes can then be used directly for classification.
        for (OWLEntity e : signature)
            if (e.isOWLClass() && !e.isBuiltIn()) laws.add(DF.getOWLSubClassOfAxiom(e.asOWLClass(),present));
    }

    private OWLClassExpression guard(OWLClassExpression c) {
        if (c.isOWLThing()) return present;
        if (c.isOWLNothing()) return c;
        return DF.getOWLObjectIntersectionOf(present,c);
    }

    /** True exactly on local members of c, false on all absent slots. */
    OWLClassExpression local(OWLClassExpression c) {
        if (present.isOWLThing()) return c;
        if (!c.isAnonymous()) return c.isOWLThing() ? present : c;
        return guard(body(c));
    }

    // Only evaluated on an existing object. Every new object position,
    // including the far end of a modal step, must check presence afresh.
    private OWLClassExpression body(OWLClassExpression c) {
        OWLClassExpression known = bodies.get(c);
        if (known == null) {
            known = translate(c);
            bodies.put(c,known);
        }
        return known;
    }

    private OWLClassExpression translate(OWLClassExpression c) {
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
                return DF.getOWLObjectMinCardinality(r.getCardinality(),r.getProperty(),filler);
            if (c instanceof OWLObjectMaxCardinality)
                return DF.getOWLObjectMaxCardinality(r.getCardinality(),r.getProperty(),filler);
            return DF.getOWLObjectExactCardinality(r.getCardinality(),r.getProperty(),filler);
        }
        if (c instanceof OWLQuantifiedObjectRestriction) {
            OWLQuantifiedObjectRestriction r = (OWLQuantifiedObjectRestriction)c;
            OWLClassExpression f = r.getFiller();
            if (Compiler.modal(r.getProperty()) && invariant(f)) return body(f);
            if (c instanceof OWLObjectSomeValuesFrom) return DF.getOWLObjectSomeValuesFrom(r.getProperty(),local(f));
            return DF.getOWLObjectAllValuesFrom(r.getProperty(),not(guard(not(body(f)))));
        }
        // Nominals compare identities at a present object. Self and data
        // restrictions introduce no additional object variable.
        return c;
    }

    // In S5 the truth of these terms agrees at all *occurrences* of an
    // object. This shortcut never forces an occurrence at a different world.
    private static boolean invariant(OWLClassExpression f) {
        if (f instanceof OWLObjectComplementOf) return invariant(((OWLObjectComplementOf)f).getOperand());
        return f.isOWLThing() || f.isOWLNothing() || f instanceof OWLObjectOneOf
            || f instanceof OWLQuantifiedObjectRestriction && Compiler.modal(((OWLQuantifiedObjectRestriction)f).getProperty());
    }

    Collection<OWLAxiom> rewrite(OWLAxiom ax) {
        if (present.isOWLThing()) return List.of(ax);
        if (ax instanceof OWLDisjointUnionAxiom) {
            OWLDisjointUnionAxiom u = (OWLDisjointUnionAxiom)ax;
            List<OWLAxiom> result = new ArrayList<>(rewrite(u.getOWLEquivalentClassesAxiom()));
            result.addAll(rewrite(u.getOWLDisjointClassesAxiom()));
            return result;
        }
        if (ax instanceof OWLNaryClassAxiom) {
            // Distinct source operands can translate to the same term (for
            // example {a} and necessarily {a}). Retain every disjoint pair.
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
