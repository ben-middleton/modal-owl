package org.modalowl;

import java.util.*;
import org.semanticweb.owlapi.model.*;
import static org.modalowl.Compiler.DF;
import static org.modalowl.Compiler.not;

/** Public tests use local witnesses. Modal operands may also hold of
 * identities absent at the selected world. */
final class S5 implements AutoCloseable {
    final Compiler compiler;
    private final LocalDl dl;
    private final LocalDl.Task task;
    private final List<Choice> choices = new ArrayList<>();
    private final OWLClassExpression named;
    private final OWLAnonymousIndividual point = DF.getOWLAnonymousIndividual();
    private final OWLAnonymousIndividual probe = DF.getOWLAnonymousIndividual();

    S5(Compiler compiler, LocalDl.Task task) {
        this.compiler = compiler;
        this.task = task;
        dl = new LocalDl(compiler.laws,task);
        named = compiler.names.isEmpty() ? DF.getOWLNothing() : DF.getOWLObjectOneOf(compiler.names);
    }

    @Override public void close() { dl.close(); }

    boolean consistent() { return exists(DF.getOWLThing(),true); }

    boolean satisfiable(OWLClassExpression term) { return exists(compiler.term(term),true); }

    boolean instance(OWLNamedIndividual a, OWLClassExpression term) {
        return !exists(DF.getOWLObjectIntersectionOf(DF.getOWLObjectOneOf(a),not(compiler.term(term))),true);
    }

    boolean same(OWLNamedIndividual a, OWLNamedIndividual b) {
        return a.equals(b) || !exists(DF.getOWLObjectIntersectionOf(
            DF.getOWLObjectOneOf(a),not(DF.getOWLObjectOneOf(b))),true);
    }

    boolean subclass(OWLClassExpression a, OWLClassExpression b) {
        return a.equals(b) || a.isOWLNothing() || b.isOWLThing()
            || !exists(DF.getOWLObjectIntersectionOf(compiler.term(a),not(compiler.term(b))),false);
    }

    /** Witness a failure of the key in one world. OWL's NAMED set can
     * contain objects beyond those denoted by the input names. The fresh
     * participants are local to this test and never become source names. */
    boolean key(OWLHasKeyAxiom key) {
        String iri = "urn:modalowl:key:" + UUID.randomUUID() + ":";
        OWLNamedIndividual x = DF.getOWLNamedIndividual(IRI.create(iri+"x"));
        OWLNamedIndividual y = DF.getOWLNamedIndividual(IRI.create(iri+"y"));
        OWLClassExpression type = compiler.term(key.getClassExpression());
        Set<OWLAxiom> violation = new LinkedHashSet<>();
        violation.add(DF.getOWLDifferentIndividualsAxiom(x,y));
        violation.add(DF.getOWLClassAssertionAxiom(type,x));
        violation.add(DF.getOWLClassAssertionAxiom(type,y));
        for (OWLObjectPropertyExpression p : key.getObjectPropertyExpressions()) {
            OWLNamedIndividual z = DF.getOWLNamedIndividual(IRI.create(iri+violation.size()));
            violation.add(DF.getOWLClassAssertionAxiom(compiler.domain.present,z));
            violation.add(DF.getOWLObjectPropertyAssertionAxiom(p,x,z));
            violation.add(DF.getOWLObjectPropertyAssertionAxiom(p,y,z));
        }
        for (OWLDataPropertyExpression p : key.getDataPropertyExpressions()) {
            OWLLiteral value = LocalDl.dataWitness();
            violation.add(DF.getOWLDataPropertyAssertionAxiom(p,x,value));
            violation.add(DF.getOWLDataPropertyAssertionAxiom(p,y,value));
        }
        return !exists(violation,false);
    }

    // Once consistency has been checked, a single local classification is
    // exact if no shared choices couple a separate point to the query.
    boolean localHierarchy() {
        return compiler.independent || compiler.diamonds.isEmpty()
            && (compiler.actual.isEmpty() || compiler.names.size() < 2);
    }

    Set<OWLClass> superclasses(OWLClass c) {
        // Top in the public hierarchy is the present domain, including when
        // a source class is necessarily equivalent to the whole local domain.
        return dl.superclasses(c.isOWLThing() ? compiler.domain.present : c);
    }

    private boolean exists(OWLClassExpression target, boolean here) {
        Set<OWLAxiom> root = new LinkedHashSet<>();
        if (!target.isOWLThing()) root.add(DF.getOWLClassAssertionAxiom(target,point));
        if (here) root.addAll(compiler.actual);
        return exists(root,here);
    }

    private boolean exists(Set<OWLAxiom> root, boolean here) {
        if (compiler.diamonds.isEmpty() && (here || localHierarchy())) return dl.possible(root);

        // The separate tests are exact whenever all missing anonymous
        // slots can be filled by absent objects. Otherwise their unrestricted
        // version is a necessary test and their padded version is sufficient.
        if (compiler.padding.isEmpty()) return separate(root,here,List.of());
        if (!separate(root,here,List.of())) return false;
        if (separate(root,here,compiler.padding)) return true;
        return new SharedWorlds(compiler,task,root,here).possible();
    }

    private boolean separate(Set<OWLAxiom> root, boolean here, List<OWLAxiom> padding) {
        List<Set<OWLAxiom>> required = new ArrayList<>();
        required.add(root);
        // A subclass counterexample may live outside the actual domain.
        if (!here && !compiler.actual.isEmpty()) required.add(compiler.actual);
        if (!compiler.names.isEmpty()) {
            if (!feasible(required,padding)) return false;
            // First forget which occurrence belongs to which name. Every
            // true diamond still needs a matching vector somewhere. Failure
            // here refutes *all* equality and named membership assignments.
            if (!compiler.diamonds.isEmpty()
                    && !new Support(padding,required,DF.getOWLNothing()).check()) return false;
        }
        if (choices.isEmpty()) {
            for (OWLNamedIndividual a : compiler.names)
                compiler.diamonds.forEach((f,p) -> choices.add(new Choice(a,p,f)));
            List<OWLNamedIndividual> earlier = new ArrayList<>();
            for (OWLNamedIndividual a : compiler.names) {
                for (OWLNamedIndividual b : earlier) choices.add(new Choice(a,DF.getOWLObjectOneOf(b),null));
                earlier.add(a);
            }
        }
        return search(required,padding);
    }

    /** One Boolean component of the rigid diagram. Choosing a positive
     * diamond adds a separate world obligation. Equality adds none. */
    private static final class Choice {
        final OWLAxiom yes, no, witness;

        Choice(OWLNamedIndividual a, OWLClassExpression value, OWLClassExpression operand) {
            yes = DF.getOWLClassAssertionAxiom(value,a);
            no = DF.getOWLClassAssertionAxiom(not(value),a);
            witness = operand == null ? null : DF.getOWLClassAssertionAxiom(operand,a);
        }
    }

    /** Depth-first search, trying all remaining bits false in one batch.
     * An inconsistent prefix rules out all its extensions. Binary search
     * finds the shortest failing prefix without iterating over its suffix. */
    private boolean search(List<Set<OWLAxiom>> required, List<OWLAxiom> padding) {
        int size = choices.size(), fixed = 0;
        BitSet yes = new BitSet();
        for (;;) {
            List<Set<OWLAxiom>> worlds = new ArrayList<>(required);
            yes.stream().mapToObj(i -> choices.get(i).witness).filter(Objects::nonNull)
                .forEach(w -> worlds.add(Collections.singleton(w)));
            List<OWLAxiom> diagram = new ArrayList<>(padding);
            for (int i = 0; i < size; i++) diagram.add(yes.get(i) ? choices.get(i).yes : choices.get(i).no);

            int rejected = size;
            boolean local = feasible(worlds,diagram);
            if (local && (compiler.diamonds.isEmpty() || new Support(diagram,worlds,named).check())) return true;
            // All the witnesses in 'worlds' depend only on the fixed
            // positive bits. A failure also excludes extensions of this
            // prefix when not all names have been assigned yet.
            int low = fixed-1;
            while (low + 1 < rejected) {
                int prefix = (low + rejected) >>> 1;
                List<OWLAxiom> partial = diagram.subList(0,padding.size()+prefix);
                boolean viable = local ? new Support(partial,worlds,named).check() : feasible(worlds,partial);
                if (viable) low = prefix;
                else rejected = prefix;
            }
            int next = yes.previousClearBit(rejected-1);
            if (next < 0) return false;
            yes.clear(next,size);
            yes.set(next);
            fixed = next+1;
        }
    }

    private boolean feasible(List<Set<OWLAxiom>> worlds, List<OWLAxiom> diagram) {
        for (Set<OWLAxiom> w : worlds) {
            List<OWLAxiom> local = new ArrayList<>(diagram);
            local.addAll(w);
            if (!dl.possible(local)) return false;
        }
        return true;
    }

    private static final class Need {
        final OWLClassExpression owner; // null for a required world
        final Set<OWLAxiom> facts;
        Need(OWLClassExpression owner, Set<OWLAxiom> facts) {
            this.owner = owner;
            this.facts = facts;
        }
    }

    /** Lazy greatest fixed point over unnamed vectors. A vector is removed
     * only if one of its witnesses is impossible even when every vector not
     * yet removed is permitted. Cyclic support is intentional. */
    private final class Support {
        private final List<OWLAxiom> shared;
        private final List<Set<OWLAxiom>> roots;
        private final OWLClassExpression pinned;
        private final Deque<Need> pending = new ArrayDeque<>();
        private final Set<OWLClassExpression> allowed = new LinkedHashSet<>();

        Support(List<OWLAxiom> diagram, List<Set<OWLAxiom>> roots, OWLClassExpression pinned) {
            this.shared = new ArrayList<>(diagram);
            this.roots = roots;
            this.pinned = pinned;
        }

        private void restart() {
            pending.clear();
            for (Set<OWLAxiom> w : roots) pending.add(new Need(null,w));
            allowed.clear();
            allowed.add(pinned);
            // An unnamed object that realizes every positive operand here
            // needs no new world. All other objects need supported vectors.
            Set<OWLClassExpression> local = new HashSet<>();
            compiler.diamonds.forEach((f,p) -> local.add(DF.getOWLObjectUnionOf(not(p),f)));
            allowed.add(DF.getOWLObjectIntersectionOf(local));
        }

        boolean check() {
            restart();
            while (!pending.isEmpty()) {
                Need need = pending.removeFirst();
                List<OWLAxiom> test = new ArrayList<>(shared);
                test.addAll(need.facts);
                OWLClassExpression cover = DF.getOWLObjectUnionOf(allowed);
                test.add(DF.getOWLSubClassOfAxiom(DF.getOWLThing(),cover));
                if (dl.possible(test)) continue;
                test.remove(test.size()-1);
                if (!dl.possible(test)) {
                    if (need.owner == null) return false;
                    // This type may still be realized by a named individual.
                    shared.add(DF.getOWLSubClassOfAxiom(need.owner,pinned));
                    restart();
                } else {
                    // Every model of the unrestricted test has some object
                    // outside the cover. Find one complete vector for it.
                    pending.addFirst(need);
                    admit(test,cover);
                }
            }
            return true;
        }

        private void admit(List<OWLAxiom> test, OWLClassExpression cover) {
            test.add(DF.getOWLClassAssertionAxiom(not(cover),probe));
            Set<OWLClassExpression> bits = new LinkedHashSet<>();
            List<OWLClassExpression> obligations = new ArrayList<>();
            compiler.diamonds.forEach((operand,label) -> {
                OWLClassExpression bit = not(label);
                test.add(DF.getOWLClassAssertionAxiom(bit,probe));
                if (!dl.possible(test)) {
                    bit = label;
                    test.set(test.size()-1,DF.getOWLClassAssertionAxiom(bit,probe));
                    obligations.add(operand);
                }
                bits.add(bit);
            });
            OWLClassExpression type = DF.getOWLObjectIntersectionOf(bits);
            if (!allowed.add(type)) throw new IllegalStateException("DL oracle returned an already covered modal type");
            for (OWLClassExpression f : obligations) {
                OWLClassExpression witness = DF.getOWLObjectIntersectionOf(not(pinned),type,f);
                pending.addFirst(new Need(type,Collections.singleton(DF.getOWLClassAssertionAxiom(witness,point))));
            }
        }
    }
}
