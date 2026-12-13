package org.modalowl;

import java.util.*;
import org.semanticweb.owlapi.model.*;
import org.semanticweb.owlapi.reasoner.*;
import static org.modalowl.IntegrationTest.*;

/** Independent semantics for two Boolean observations. Duplicate worlds
 * with the same valuation are immaterial. The fifteen nonempty subsets of
 * {00,01,10,11} exhaust the relevant S5 clusters. */
final class ExhaustiveS5Test {
    private static final OWLClass A = cls("A"), B = cls("B");

    private static int extension(OWLClassExpression term, int worlds) {
        return extension(term,worlds,worlds);
    }

    private static int extension(OWLClassExpression term, int worlds, int present) {
        if (term.isOWLThing()) return present;
        if (term.isOWLNothing()) return 0;
        if (term.equals(A)) return present & 0b1010;
        if (term.equals(B)) return present & 0b1100;
        if (term instanceof OWLObjectComplementOf)
            return worlds ^ extension(((OWLObjectComplementOf)term).getOperand(),worlds,present);
        if (term instanceof OWLObjectSomeValuesFrom)
            return extension(((OWLObjectSomeValuesFrom)term).getFiller(),worlds,present) != 0 ? worlds : 0;
        if (term instanceof OWLObjectAllValuesFrom)
            return extension(((OWLObjectAllValuesFrom)term).getFiller(),worlds,present) == worlds ? worlds : 0;
        if (term instanceof OWLObjectIntersectionOf) {
            int result = worlds;
            for (OWLClassExpression c : ((OWLObjectIntersectionOf)term).getOperands()) result &= extension(c,worlds,present);
            return result;
        }
        if (term instanceof OWLObjectUnionOf) {
            int result = 0;
            for (OWLClassExpression c : ((OWLObjectUnionOf)term).getOperands()) result |= extension(c,worlds,present);
            return result;
        }
        throw new AssertionError(term);
    }

    private static OWLClassExpression formula(Random random, int depth, boolean varying) {
        if (depth == 0) {
            if (varying && random.nextInt(3) == 0) return random.nextBoolean() ? df.getOWLThing() : df.getOWLNothing();
            return random.nextBoolean() ? A : B;
        }
        OWLClassExpression x = formula(random,depth-1,varying);
        switch (random.nextInt(5)) {
            case 0: return possible(x);
            case 1: return necessary(x);
            case 2: return df.getOWLObjectComplementOf(x);
            default:
                OWLClassExpression y = formula(random,depth-1,varying);
                if (x.equals(y)) return x;
                return random.nextBoolean() ? df.getOWLObjectIntersectionOf(x,y) : df.getOWLObjectUnionOf(x,y);
        }
    }

    // In the two-object model, A is the subject's bit and B is the
    // neighbour's bit. Switching subjects exchanges valuations 01 and 10.
    private static int swap(int worlds) {
        return (worlds & 0b1001) | ((worlds & 0b0010) << 1) | ((worlds & 0b0100) >> 1);
    }

    // Here A and B observe the local existence of p and q. The domain
    // is one of {p}, {q}, {p,q}. The actual world must be the last of
    // these. An absent subject still sees every world and satisfies both
    // negated observations.
    private static void varying(OWLNamedIndividual p, OWLNamedIndividual q) throws Exception {
        OWLObjectProperty u = df.getOWLTopObjectProperty();
        OWLOntology o = manager().createOntology(Set.of(
            df.getOWLDifferentIndividualsAxiom(p,q),
            df.getOWLSubClassOfAxiom(df.getOWLThing(),df.getOWLObjectOneOf(p,q)),
            df.getOWLEquivalentClassesAxiom(A,df.getOWLObjectHasValue(u,p)),
            df.getOWLEquivalentClassesAxiom(B,df.getOWLObjectSomeValuesFrom(u,df.getOWLObjectOneOf(q)))));
        OWLReasoner r = ModalOWL.dlReasonerFactory().createReasoner(o);
        try {
            require(r.isConsistent(),"varying two-name cluster");
            Random random = new Random(903);
            for (int i = 0; i < 24; i++) {
                OWLClassExpression x = formula(random,4,true), y = formula(random,3,true);
                boolean sat = false, inclusion = true, atP = true, atQ = true;
                for (int worlds = 0b1000; worlds <= 0b1110; worlds += 2) {
                    int pWorlds = worlds & 0b1010, qWorlds = worlds & 0b1100;
                    int leftP = extension(x,worlds,pWorlds), leftQ = extension(x,worlds,qWorlds);
                    sat |= ((leftP | leftQ) & 0b1000) != 0;
                    atP &= (leftP & 0b1000) != 0;
                    atQ &= (leftQ & 0b1000) != 0;
                    inclusion &= (pWorlds & leftP & ~extension(y,worlds,pWorlds)) == 0
                        && (qWorlds & leftQ & ~extension(y,worlds,qWorlds)) == 0;
                }
                require(r.isSatisfiable(x) == sat,"varying satisfiability of " + x);
                require(r.isEntailed(df.getOWLClassAssertionAxiom(x,p)) == atP,"varying p in " + x);
                require(r.isEntailed(df.getOWLClassAssertionAxiom(x,q)) == atQ,"varying q in " + x);
                require(r.isEntailed(df.getOWLSubClassOfAxiom(x,y)) == inclusion,
                    "varying inclusion of " + x + " in " + y);
            }
        } finally { r.dispose(); }
    }

    static void run() throws Exception {
        OWLNamedIndividual p = df.getOWLNamedIndividual(IRI.create(BASE+"p"));
        OWLNamedIndividual q = df.getOWLNamedIndividual(IRI.create(BASE+"q"));
        varying(p,q);
        OWLObjectProperty edge = df.getOWLObjectProperty(IRI.create(BASE+"partner"));
        OWLClassExpression law = df.getOWLObjectUnionOf(df.getOWLObjectComplementOf(A),possible(B));
        OWLAxiom gci = df.getOWLSubClassOfAxiom(df.getOWLThing(),law);
        OWLAxiom universal = df.getOWLSubClassOfAxiom(df.getOWLThing(),
            df.getOWLObjectAllValuesFrom(df.getOWLTopObjectProperty(),df.getOWLThing()));
        List<Set<OWLAxiom>> cases = List.of(Set.of(gci),Set.of(gci,universal),
            Set.of(gci,df.getOWLSubClassOfAxiom(df.getOWLThing(),df.getOWLObjectOneOf(p)),
                df.getOWLClassAssertionAxiom(A,p)),
            Set.of(gci,df.getOWLSubClassOfAxiom(df.getOWLThing(),df.getOWLObjectOneOf(p,q)),
                // Both partners exist throughout this fixed two-object fixture.
                df.getOWLSubClassOfAxiom(df.getOWLThing(),df.getOWLObjectSomeValuesFrom(
                    df.getOWLTopObjectProperty(),df.getOWLObjectOneOf(p))),
                df.getOWLSymmetricObjectPropertyAxiom(edge),df.getOWLIrreflexiveObjectPropertyAxiom(edge),
                df.getOWLSubClassOfAxiom(df.getOWLObjectOneOf(p),df.getOWLObjectHasValue(edge,q)),
                df.getOWLEquivalentClassesAxiom(B,df.getOWLObjectSomeValuesFrom(edge,A)),
                df.getOWLClassAssertionAxiom(A,p),df.getOWLClassAssertionAxiom(df.getOWLObjectComplementOf(A),q)));
        for (int i = 0; i < cases.size(); i++) {
            Random random = new Random(237);
            OWLReasoner r = new ReasonerInfo.Factory().createReasoner(manager().createOntology(cases.get(i)));
            try {
                for (int j = 0; j < 32; j++) {
                    OWLClassExpression x = formula(random,4,false), y = formula(random,3,false);
                    boolean satisfiable = false, necessaryInclusion = true, instance = true, neighbour = true;
                    for (int worlds = 1; worlds < 16; worlds++) {
                        if (extension(law,worlds) != worlds) continue;
                        int points = i >= 2 ? extension(A,worlds) : worlds;
                        if (i == 3) {
                            if (extension(law,swap(worlds)) != swap(worlds)) continue;
                            points &= ~extension(B,worlds);
                        }
                        if (points == 0) continue;
                        int left = extension(x,worlds), right = extension(y,worlds);
                        satisfiable |= (points & left) != 0;
                        necessaryInclusion &= (left & ~right) == 0;
                        instance &= (points & ~left) == 0;
                        if (i == 3) {
                            int other = extension(x,swap(worlds));
                            satisfiable |= (swap(points) & other) != 0;
                            necessaryInclusion &= (other & ~extension(y,swap(worlds))) == 0;
                            neighbour &= (swap(points) & ~other) == 0;
                        }
                    }
                    String input = "case " + i + ", " + x + " vs " + y;
                    require(r.isSatisfiable(x) == satisfiable,"satisfiability " + input);
                    require(r.isEntailed(df.getOWLSubClassOfAxiom(x,y)) == necessaryInclusion,"subsumption " + input);
                    if (i >= 2) require(r.isEntailed(df.getOWLClassAssertionAxiom(x,p)) == instance,"instance " + input);
                    if (i == 3) require(r.isEntailed(df.getOWLClassAssertionAxiom(x,q)) == neighbour,"neighbour " + input);
                }
            } finally { r.dispose(); }
        }
    }
}
