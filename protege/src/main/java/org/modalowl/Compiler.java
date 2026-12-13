package org.modalowl;

import java.util.*;
import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.model.*;
import org.semanticweb.owlapi.profiles.*;
import org.semanticweb.owlapi.profiles.violations.UseOfReservedVocabularyForObjectPropertyIRI;
import org.semanticweb.owlapi.util.OWLObjectDuplicator;

/** Compile a snapshot of the imports closure and the current query together.
 * The editor encodes both operators using one private property, with some
 * for diamond and only for box. No user property can constrain this role. */
final class Compiler {
    static final IRI MODAL_ROLE = IRI.create("http://www.w3.org/2002/07/owl#ModalOWLPossibilityMarker");
    static final OWLDataFactory DF = OWLManager.getOWLDataFactory();
    private static final OWLObjectProperty MARKER = DF.getOWLObjectProperty(MODAL_ROLE);
    final Set<OWLAxiom> laws = new LinkedHashSet<>();
    final Set<OWLAxiom> actual = new LinkedHashSet<>();
    final Set<OWLNamedIndividual> names = new TreeSet<>();
    final boolean independent;
    final Presence domain;
    final List<OWLAxiom> padding = new ArrayList<>();
    final Map<OWLClassExpression,OWLClass> diamonds = new LinkedHashMap<>();
    private final Map<OWLClassExpression,OWLClassExpression> terms = new HashMap<>();
    private final String prefix = "urn:modalowl:" + UUID.randomUUID() + ":";

    static boolean modal(OWLObjectPropertyExpression p) { return MARKER.equals(p); }

    Compiler(Collection<OWLAxiom> source, Collection<? extends OWLClassExpression> queries) {
        Set<OWLAxiom> axioms = new LinkedHashSet<>();
        for (OWLAxiom a : source) if (a.isLogicalAxiom() || a instanceof OWLDeclarationAxiom)
            axioms.add(a.getAxiomWithoutAnnotations());
        Set<OWLEntity> signature = validate(axioms,queries);
        for (OWLEntity e : signature) {
            if (e instanceof OWLNamedIndividual) names.add(e.asOWLNamedIndividual());
            if (!e.isBuiltIn() && !e.equals(MARKER)) laws.add(DF.getOWLDeclarationAxiom(e));
        }
        // Names occurring only in facts at the point are harmless. In the
        // converse construction each world permutes the local interpretation
        // within counterpart classes, keeping the actual names fixed.
        independent = !signature.contains(DF.getOWLTopObjectProperty())
            && queries.stream().allMatch(c -> c.getIndividualsInSignature().isEmpty())
            && axioms.stream().noneMatch(Compiler::couplesWorlds);
        domain = new Presence(IRI.create(prefix+"present"),signature,laws);
        // The whole signature, including declarations and query-only names,
        // occurs at the actual world. Other worlds have their own domain.
        for (OWLNamedIndividual a : names) actual.add(DF.getOWLClassAssertionAxiom(domain.present,a));
        Translation translation = new Translation(independent);
        for (OWLClassExpression root : AnonymousAssertions.rollUp(axioms))
            actual.add(DF.getOWLClassAssertionAxiom(translation.rewrite(domain.local(root)),DF.getOWLAnonymousIndividual()));
        for (OWLAxiom a : axioms) if (a.isLogicalAxiom()) {
            if (!a.getAnonymousIndividuals().isEmpty()) continue;
            Set<OWLAxiom> dest = a instanceof OWLClassAssertionAxiom || a instanceof OWLPropertyAssertionAxiom
                ? actual : laws;
            for (OWLAxiom guarded : domain.rewrite(a)) dest.add(translation.rewrite(guarded));
        }
        for (OWLClassExpression q : queries) terms.put(q,translation.rewrite(domain.local(q)));
        if (independent && signature.contains(MARKER)) {
            OWLObjectProperty counterpart = DF.getOWLObjectProperty(IRI.create(prefix + "counterpart"));
            laws.add(DF.getOWLReflexiveObjectPropertyAxiom(counterpart));
            laws.add(DF.getOWLSymmetricObjectPropertyAxiom(counterpart));
            laws.add(DF.getOWLTransitiveObjectPropertyAxiom(counterpart));
        }
        // Reflexivity. The converse needs a witness, possibly in another world.
        diamonds.forEach((operand,label) -> {
            laws.add(DF.getOWLSubClassOfAxiom(operand,label));
            // The separate-world shortcut can complete a missing anonymous
            // identity by absence only if the new slot respects this label.
            OWLClassExpression absent = translation.absent(operand);
            if (!absent.isOWLNothing()) {
                OWLClassExpression allowed = names.isEmpty() ? label
                    : DF.getOWLObjectUnionOf(label,DF.getOWLObjectOneOf(names));
                padding.add(DF.getOWLSubClassOfAxiom(absent,allowed));
            }
        });
    }

    private static boolean couplesWorlds(OWLAxiom a) {
        if (!a.isLogicalAxiom()) return false;
        if (a instanceof OWLHasKeyAxiom) return true;
        if (!(a instanceof OWLIndividualAxiom)) return !a.getIndividualsInSignature().isEmpty();
        // Including a nominal inside the scope of either operator observes
        // the rigid name in a different world, even in an actual assertion.
        for (OWLClassExpression c : a.getNestedClassExpressions()) {
            if (c instanceof OWLQuantifiedObjectRestriction
                    && modal(((OWLQuantifiedObjectRestriction)c).getProperty())
                    && !c.getIndividualsInSignature().isEmpty()) return true;
        }
        return false;
    }

    OWLClassExpression term(OWLClassExpression q) {
        return Objects.requireNonNull(terms.get(q),"Uncompiled query expression");
    }

    boolean contains(OWLClassExpression q) { return terms.containsKey(q); }

    static OWLClassExpression not(OWLClassExpression c) {
        if (c.isOWLThing()) return DF.getOWLNothing();
        if (c.isOWLNothing()) return DF.getOWLThing();
        if (c instanceof OWLObjectComplementOf) return ((OWLObjectComplementOf)c).getOperand();
        return DF.getOWLObjectComplementOf(c);
    }

    /** OWLAPI's visitor handles the full DL grammar, including modal fillers
     * inside qualified cardinalities, ranges, disjoint unions and keys. */
    private final class Translation extends OWLObjectDuplicator {
        private final boolean direct;
        private final Map<OWLClassExpression,OWLClass> symbols = new HashMap<>();
        private int nextClass;
        Translation(boolean direct) { super(DF); this.direct = direct; }

        private OWLClass fresh() { return DF.getOWLClass(IRI.create(prefix + nextClass++)); }

        <T extends OWLObject> T rewrite(T input) {
            if (!input.getObjectPropertiesInSignature().contains(MARKER)) return input;
            return duplicateObject(input);
        }

        @Override public void visit(OWLAnonymousIndividual a) { setLastObject(a); }

        @Override public void visit(OWLObjectProperty p) {
            if (modal(p)) throw new IllegalArgumentException("The internal modal property is reserved for 'possibly' and 'necessarily'.");
            super.visit(p);
        }

        @Override public void visit(OWLObjectSomeValuesFrom c) {
            if (modal(c.getProperty())) operator(c,false);
            else super.visit(c);
        }

        @Override public void visit(OWLObjectAllValuesFrom c) {
            if (modal(c.getProperty())) operator(c,true);
            else super.visit(c);
        }

        // Evaluate a translated operand on an absent anonymous slot.
        // Modal symbols retain their shared truth. Every ordinary property
        // restriction is inside its own presence guard.
        private OWLClassExpression absent(OWLClassExpression c) {
            if (c.isOWLThing() || symbols.containsValue(c)) return c;
            if (c instanceof OWLObjectComplementOf)
                return not(absent(((OWLObjectComplementOf)c).getOperand()));
            if (!(c instanceof OWLNaryBooleanClassExpression)) return DF.getOWLNothing();
            boolean and = c instanceof OWLObjectIntersectionOf;
            Set<OWLClassExpression> parts = new LinkedHashSet<>();
            for (OWLClassExpression child : ((OWLNaryBooleanClassExpression)c).getOperands()) {
                OWLClassExpression x = absent(child);
                if (and ? x.isOWLNothing() : x.isOWLThing()) return x;
                if (!x.isOWLThing() && !x.isOWLNothing()) parts.add(x);
            }
            if (parts.isEmpty()) return and ? DF.getOWLThing() : DF.getOWLNothing();
            if (parts.size() == 1) return parts.iterator().next();
            return and ? DF.getOWLObjectIntersectionOf(parts) : DF.getOWLObjectUnionOf(parts);
        }

        private void operator(OWLQuantifiedObjectRestriction expression, boolean box) {
            OWLClass known = symbols.get(expression);
            if (known != null) { setLastObject(known); return; }
            OWLClassExpression local = rewrite(expression.getFiller());
            if (direct) {
                OWLObjectProperty role = DF.getOWLObjectProperty(IRI.create(prefix + "counterpart"));
                setLastObject(box ? DF.getOWLObjectAllValuesFrom(role,local) : DF.getOWLObjectSomeValuesFrom(role,local));
                return;
            }
            // In S5 a modal formula already has the same truth value at
            // every world, including those where this object is absent.
            OWLClassExpression positive = local instanceof OWLObjectComplementOf ? not(local) : local;
            boolean invariant = positive.isOWLThing() || positive.isOWLNothing()
                || symbols.containsValue(positive);
            OWLClassExpression meaning = local;
            if (!invariant) {
                OWLClass label = diamonds.computeIfAbsent(box ? not(local) : local,key -> fresh());
                meaning = box ? not(label) : label;
            }
            // Keep distinct source terms structurally distinct. Otherwise
            // OWLAPI's set-valued DisjointClasses({a}, box {a}, C) would
            // drop the disjointness of the first two operands.
            OWLClass symbol = !invariant && !box ? meaning.asOWLClass() : fresh();
            if (!symbol.equals(meaning)) laws.add(DF.getOWLEquivalentClassesAxiom(symbol,meaning));
            symbols.put(expression,symbol);
            setLastObject(symbol);
        }
    }

    private static Set<OWLEntity> validate(Set<OWLAxiom> axioms, Collection<? extends OWLClassExpression> queries) {
        Set<OWLAxiom> validation = new HashSet<>(axioms);
        for (OWLClassExpression c : queries) {
            if (!c.getAnonymousIndividuals().isEmpty())
                throw ProfileViolation.invalid(c,"Nominals and value restrictions require named individuals.");
            if (c.isAnonymous()) validation.add(DF.getOWLSubClassOfAxiom(c,DF.getOWLThing()));
            else validation.add(DF.getOWLDeclarationAxiom(c.asOWLClass()));
        }
        Set<OWLEntity> signature = new HashSet<>();
        Set<OWLDatatype> definitions = new HashSet<>();
        for (OWLAxiom a : validation) {
            signature.addAll(a.getSignature());
            if (a instanceof SWRLRule)
                throw ProfileViolation.invalid(a,"SWRL rules are outside OWL 2 DL.");
            if (a instanceof OWLDatatypeDefinitionAxiom && !definitions.add(((OWLDatatypeDefinitionAxiom)a).getDatatype()))
                throw ProfileViolation.invalid(a,"This datatype has multiple definitions.");
            // OWLAPI 4 misses some uses inside expressions.
            if (a.isLogicalAxiom() && a.getDataPropertiesInSignature().contains(DF.getOWLTopDataProperty())
                    && !(a instanceof OWLSubDataPropertyOfAxiom
                        && ((OWLSubDataPropertyOfAxiom)a).getSuperProperty().isOWLTopDataProperty()
                        && !((OWLSubDataPropertyOfAxiom)a).getSubProperty().isOWLTopDataProperty())) {
                OWLObject subject = axioms.contains(a) ? a : ((OWLSubClassOfAxiom)a).getSubClass();
                throw ProfileViolation.invalid(subject,"owl:topDataProperty is allowed only as a superproperty.");
            }
        }
        // Entity kinds have already been resolved by the parser. Include
        // implicit declarations so programmatic and fresh queries work too.
        for (OWLEntity e : signature) if (!e.isBuiltIn()) validation.add(DF.getOWLDeclarationAxiom(e));
        try {
            OWLOntologyManager m = OWLManager.createOWLOntologyManager();
            OWLProfileReport report = new OWL2DLProfile().checkOntology(m.createOntology(validation));
            for (OWLProfileViolation v : report.getViolations()) {
                if (v instanceof UseOfReservedVocabularyForObjectPropertyIRI && MARKER.equals(v.getExpression())) continue;
                throw ProfileViolation.describe(v,axioms);
            }
        } catch (OWLOntologyCreationException e) { throw new IllegalArgumentException(e); }
        return signature;
    }
}
