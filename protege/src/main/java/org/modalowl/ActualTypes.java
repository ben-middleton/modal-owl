package org.modalowl;

import java.util.*;
import org.semanticweb.owlapi.model.*;
import org.semanticweb.owlapi.reasoner.*;
import org.semanticweb.owlapi.reasoner.impl.*;

/** Lazily cache actual memberships independently of necessary inclusions. */
final class ActualTypes {
    private final S5 engine;
    private final Collection<OWLNamedIndividual> individuals;
    private final Collection<OWLClass> classes;
    private final Map<OWLNamedIndividual,Map<OWLClassExpression,Boolean>> rows = new HashMap<>();
    private final Map<OWLNamedIndividual,OWLNamedIndividualNode> aliases = new HashMap<>();
    private boolean complete;

    ActualTypes(S5 engine, Collection<OWLNamedIndividual> individuals, Collection<OWLClass> classes) {
        this.engine = engine;
        this.individuals = individuals;
        this.classes = classes;
    }

    boolean includes(OWLNamedIndividual a, OWLClassExpression c) {
        return rows.computeIfAbsent(a,k -> new HashMap<>()).computeIfAbsent(c,k ->
            c.isOWLThing() || !c.isOWLNothing() && engine.instance(a,c));
    }

    void precompute(ReasonerProgressMonitor monitor) {
        int i = 0;
        for (OWLNamedIndividual a : individuals) {
            types(a);
            monitor.reasonerTaskProgressChanged(++i,individuals.size());
        }
        complete = true;
    }

    boolean isComplete() { return complete; }

    Set<OWLClass> types(OWLNamedIndividual a) {
        Set<OWLClass> result = new LinkedHashSet<>();
        for (OWLClass c : classes) if (includes(a,c)) result.add(c);
        return result;
    }

    OWLNamedIndividualNode same(OWLNamedIndividual a) {
        if (!aliases.containsKey(a)) {
            Set<OWLNamedIndividual> group = new LinkedHashSet<>();
            group.add(a);
            for (OWLNamedIndividual b : individuals) if (engine.same(a,b)) group.add(b);
            OWLNamedIndividualNode node = new OWLNamedIndividualNode(group);
            for (OWLNamedIndividual b : group) aliases.put(b,node);
        }
        return aliases.get(a);
    }

    OWLNamedIndividualNodeSet instances(OWLClassExpression c, Set<OWLClass> stricter, IndividualNodeSetPolicy policy) {
        Set<OWLNamedIndividual> seen = new HashSet<>();
        OWLNamedIndividualNodeSet result = new OWLNamedIndividualNodeSet();
        for (OWLNamedIndividual a : individuals) {
            if (seen.contains(a) || !includes(a,c)) continue;
            if (!stricter.isEmpty() && !Collections.disjoint(types(a),stricter)) continue;
            OWLNamedIndividualNode node = policy == IndividualNodeSetPolicy.BY_SAME_AS
                ? same(a) : new OWLNamedIndividualNode(a);
            seen.addAll(node.getEntities());
            result.addNode(node);
        }
        return result;
    }
}
