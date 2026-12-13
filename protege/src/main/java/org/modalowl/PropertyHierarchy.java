package org.modalowl;

import java.util.*;
import java.util.function.*;
import org.semanticweb.owlapi.model.OWLPropertyExpression;
import org.semanticweb.owlapi.reasoner.Node;

/** Lazy property preorder. Only look up relationships needed for the
 * requested node, grouping equivalent properties before the direct filter. */
final class PropertyHierarchy<P extends OWLPropertyExpression> {
    private final Set<P> signature;
    private final BiPredicate<P,P> included, disjoint;
    private final Function<Set<P>,Node<P>> group;

    PropertyHierarchy(Set<P> signature, BiPredicate<P,P> included, BiPredicate<P,P> disjoint,
                      Function<Set<P>,Node<P>> group) {
        this.signature = signature;
        this.included = included;
        this.disjoint = disjoint;
        this.group = group;
    }

    private boolean strict(P p, P q) { return included.test(p,q) && !included.test(q,p); }

    Node<P> equivalents(P p) {
        Set<P> members = new LinkedHashSet<>();
        members.add(p);
        for (P q : signature) if (included.test(p,q) && included.test(q,p)) members.add(q);
        return group.apply(members);
    }

    private Set<Node<P>> nodes(Collection<P> candidates) {
        Set<P> seen = new HashSet<>();
        Set<Node<P>> result = new LinkedHashSet<>();
        for (P q : candidates) if (!seen.contains(q)) {
            Node<P> node = equivalents(q);
            seen.addAll(node.getEntities());
            result.add(node);
        }
        return result;
    }

    Set<Node<P>> disjoints(P p) {
        List<P> candidates = new ArrayList<>();
        for (P q : signature) if (disjoint.test(p,q)) candidates.add(q);
        return nodes(candidates);
    }

    Set<Node<P>> relatives(P p, boolean below, boolean direct) {
        BiPredicate<P,P> precedes = below ? (x,y) -> strict(y,x) : this::strict;
        List<P> candidates = new ArrayList<>();
        for (P q : signature) if (precedes.test(p,q)) candidates.add(q);
        if (!direct) return nodes(candidates);
        List<P> nearest = new ArrayList<>();
        for (P q : candidates)
            if (candidates.stream().noneMatch(m -> precedes.test(m,q))) nearest.add(q);
        return nodes(nearest);
    }
}
