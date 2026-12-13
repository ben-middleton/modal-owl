package org.modalowl;

import java.util.*;
import java.util.concurrent.TimeUnit;
import java.util.function.Supplier;
import org.semanticweb.HermiT.Configuration;
import org.semanticweb.HermiT.Reasoner;
import org.semanticweb.HermiT.tableau.ReasoningTaskDescription;
import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.model.*;
import org.semanticweb.owlapi.reasoner.*;

/** Ordinary OWL 2 DL oracle. Additional assertions and GCIs belong to one
 * tableau call only. No changes are made to the user's ontology. */
final class LocalDl implements AutoCloseable {
    static final class Task {
        private volatile Reasoner active;
        private volatile boolean interrupted;
        private long start, timeout;

        void begin(long millis) {
            interrupted = false;
            start = System.nanoTime();
            timeout = millis;
        }

        void interrupt() {
            interrupted = true;
            Reasoner r = active;
            if (r != null) r.interrupt();
        }

        void check() {
            if (interrupted || Thread.currentThread().isInterrupted()) throw new ReasonerInterruptedException();
            if (timeout > 0 && TimeUnit.NANOSECONDS.toMillis(System.nanoTime() - start) >= timeout)
                throw new TimeOutException();
        }
    }

    private final Task task;
    private final Reasoner dl;

    /** A shared, existentially quantified data value, using HermiT's own
     * representation for data variables in a key counterexample. */
    static OWLLiteral dataWitness() {
        OWLDatatype variable = Compiler.DF.getOWLDatatype(IRI.create("internal:anonymous-constants"));
        return Compiler.DF.getOWLLiteral("internal:constant-" + UUID.randomUUID(),variable);
    }

    LocalDl(Set<OWLAxiom> laws, Task task) {
        this.task = task;
        task.check();
        Configuration config = new Configuration();
        if (task.timeout > 0 && task.timeout < Long.MAX_VALUE) config.individualTaskTimeout = task.timeout;
        try {
            dl = new Reasoner(config,OWLManager.createOWLOntologyManager().createOntology(laws));
        } catch (OWLOntologyCreationException e) { throw new ReasonerInternalException(e); }
    }

    private <T> T run(Supplier<T> query) {
        task.active = dl;
        try {
            task.check();
            T result = query.get();
            task.check();
            return result;
        } finally { task.active = null; }
    }

    boolean possible(Collection<OWLAxiom> extra) {
        if (extra.isEmpty()) return run(dl::isConsistent);
        // Load *both* fact sets. The one-flag overload used for isolated
        // concept satisfiability may skip permanent facts when HermiT has
        // normalized a singleton inclusion to an assertion.
        return run(() -> dl.getTableau(extra.toArray(new OWLAxiom[0])).isSatisfiable(
            true,true,null,null,null,null,null,ReasoningTaskDescription.isABoxSatisfiable()));
    }

    Set<OWLClass> superclasses(OWLClass c) {
        return run(() -> {
            Set<OWLClass> result = new HashSet<>(dl.getEquivalentClasses(c).getEntities());
            result.addAll(dl.getSuperClasses(c,false).getFlattened());
            return result;
        });
    }

    @Override public void close() { dl.dispose(); }
}
