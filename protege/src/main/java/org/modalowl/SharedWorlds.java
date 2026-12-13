package org.modalowl;

import java.util.*;
import org.semanticweb.owlapi.model.*;
import org.semanticweb.owlapi.util.OWLObjectDuplicator;
import static org.modalowl.Compiler.DF;
import static org.modalowl.Compiler.not;

/**
 * Joint ordinary-DL test for an S5 cluster. Each world has private local
 * predicates over the same identities. Names and diamond labels are shared.
 * This matters even for unnamed objects: a box can require two distinct
 * successors to exist at every world.
 *
 * A witness for one unnamed object can serve all objects of its modal
 * type, by adding copies of that world with those two identities swapped.
 * Each iteration either finishes or provides one previously missing
 * (name or unnamed type, diamond) witness. See formal-results/s5-dl.md.
 */
final class SharedWorlds {
    private final Compiler compiler;
    private final LocalDl.Task task;
    private final Set<OWLAxiom> laws = new LinkedHashSet<>(), facts = new LinkedHashSet<>();
    private final Map<OWLClass,Set<OWLClassExpression>> bodies = new LinkedHashMap<>();
    private final Map<OWLClass,OWLClassExpression> operands = new LinkedHashMap<>();
    private final OWLClassExpression named;
    private final OWLObjectProperty match = DF.getOWLObjectProperty(fresh());
    private final boolean keyTest;

    private static IRI fresh() { return IRI.create("urn:modalowl:" + UUID.randomUUID()); }

    SharedWorlds(Compiler compiler, LocalDl.Task task, Set<OWLAxiom> root, boolean here) {
        this.compiler = compiler;
        this.task = task;
        named = compiler.names.isEmpty() ? DF.getOWLNothing() : DF.getOWLObjectOneOf(compiler.names);
        keyTest = root.stream().anyMatch(a -> !compiler.names.containsAll(a.getIndividualsInSignature()));
        laws.addAll(compiler.laws);
        facts.addAll(root);
        compiler.diamonds.forEach((f,p) -> {
            operands.put(p,f);
            bodies.put(p,new LinkedHashSet<>(List.of(f)));
            preserve(p);
            preserve(not(p));
        });
        if (!bodies.isEmpty() && !compiler.names.isEmpty()) {
            for (OWLNamedIndividual a : compiler.names) preserve(DF.getOWLObjectOneOf(a));
            preserve(not(named));
        }
        World second = addWorld();
        if (!here) for (OWLAxiom a : compiler.actual) facts.add(second.duplicateObject(a));
    }

    private void preserve(OWLClassExpression c) {
        laws.add(DF.getOWLSubClassOfAxiom(c,DF.getOWLObjectAllValuesFrom(match,c)));
    }

    /** Rename by entity kind, so a class can share its IRI with a name. */
    private final class World extends OWLObjectDuplicator {
        private final Map<OWLEntity,OWLEntity> local = new HashMap<>();
        World() { super(DF); }

        @Override public void visit(OWLClass c) {
            setLastObject(c.isBuiltIn() || operands.containsKey(c) ? c
                : local.computeIfAbsent(c,k -> DF.getOWLClass(fresh())));
        }
        @Override public void visit(OWLObjectProperty p) {
            setLastObject(p.isBuiltIn() ? p : local.computeIfAbsent(p,k -> DF.getOWLObjectProperty(fresh())));
        }
        @Override public void visit(OWLDataProperty p) {
            setLastObject(p.isBuiltIn() ? p : local.computeIfAbsent(p,k -> DF.getOWLDataProperty(fresh())));
        }
    }

    private World addWorld() {
        task.check();
        World w = new World();
        for (OWLAxiom ax : compiler.laws) {
            if (keyTest && ax instanceof OWLHasKeyAxiom)
                localKey(w.duplicateObject((OWLHasKeyAxiom)ax),w.duplicateObject(compiler.domain.present));
            else laws.add(w.duplicateObject(ax));
        }
        operands.forEach((p,f) -> bodies.get(p).add(w.duplicateObject(f)));
        return w;
    }

    // A key counterexample uses temporary NAMED participants in world zero.
    // Other worlds need only the original names as subjects and object
    // values. Project each key role to its locally present named values.
    private void localKey(OWLHasKeyAxiom key, OWLClass present) {
        if (compiler.names.isEmpty()) return;
        Set<OWLPropertyExpression> properties = new LinkedHashSet<>(key.getDataPropertyExpressions());
        for (OWLObjectPropertyExpression r : key.getObjectPropertyExpressions()) {
            OWLObjectProperty copy = DF.getOWLObjectProperty(fresh());
            properties.add(copy);
            for (OWLNamedIndividual a : compiler.names) {
                OWLClassExpression one = DF.getOWLObjectOneOf(a);
                laws.add(DF.getOWLSubClassOfAxiom(
                    DF.getOWLObjectSomeValuesFrom(r,DF.getOWLObjectIntersectionOf(present,one)),
                    DF.getOWLObjectSomeValuesFrom(copy,one)));
            }
        }
        laws.add(DF.getOWLHasKeyAxiom(DF.getOWLObjectIntersectionOf(named,key.getClassExpression()),properties));
    }

    boolean possible() {
        for (;;) {
            try (LocalDl dl = new LocalDl(laws,task)) {
                if (!dl.possible(facts)) return false;
                if (bodies.isEmpty()) return true;
                List<OWLAxiom> test = new ArrayList<>(facts);
                Map<OWLClass,OWLClassExpression> coverage = new LinkedHashMap<>();
                bodies.forEach((p,fs) -> {
                    OWLClassExpression witness = DF.getOWLObjectUnionOf(fs);
                    // Try the given identities first, with no permutations.
                    test.add(DF.getOWLSubClassOfAxiom(p,witness));
                    coverage.put(p,DF.getOWLObjectSomeValuesFrom(match,witness));
                });
                if (dl.possible(test)) return true;
                test.clear();
                test.addAll(facts);
                boolean complete = true;
                for (Map.Entry<OWLClass,OWLClassExpression> entry : coverage.entrySet()) {
                    OWLClass p = entry.getKey();
                    OWLClassExpression goal = entry.getValue();
                    if (canRequire(dl,test,p,goal)) continue;
                    OWLClassExpression owner = missing(dl,test,p,goal);
                    World w = addWorld();
                    OWLClassExpression f = w.duplicateObject(operands.get(p));
                    laws.add(DF.getOWLSubClassOfAxiom(owner,DF.getOWLObjectSomeValuesFrom(match,f)));
                    complete = false;
                    break;
                }
                if (complete) return true;
            }
        }
    }

    // Retain each successful restriction only during this search for a
    // missing witness. It need not hold in the final, larger set of worlds.
    private static boolean canRequire(LocalDl dl, List<OWLAxiom> test,
            OWLClassExpression owner, OWLClassExpression goal) {
        test.add(DF.getOWLSubClassOfAxiom(owner,goal));
        if (dl.possible(test)) return true;
        test.remove(test.size()-1);
        return false;
    }

    // Invariant: test is feasible, but covering all of owner is impossible.
    // Split by rigid name, then by each bit of an unnamed type. A new world
    // must supply this witness only IF that name/type has the positive bit.
    private OWLClassExpression missing(LocalDl dl, List<OWLAxiom> test, OWLClass p, OWLClassExpression goal) {
        for (OWLNamedIndividual a : compiler.names) {
            OWLClassExpression one = DF.getOWLObjectIntersectionOf(p,DF.getOWLObjectOneOf(a));
            if (!canRequire(dl,test,one,goal)) return one;
        }
        Set<OWLClassExpression> bits = new LinkedHashSet<>();
        bits.add(p);
        if (!compiler.names.isEmpty()) bits.add(not(named));
        for (OWLClass q : bodies.keySet()) if (!p.equals(q)) {
            bits.add(not(q));
            if (canRequire(dl,test,DF.getOWLObjectIntersectionOf(bits),goal)) {
                bits.remove(not(q));
                bits.add(q);
            }
        }
        return DF.getOWLObjectIntersectionOf(bits);
    }
}
