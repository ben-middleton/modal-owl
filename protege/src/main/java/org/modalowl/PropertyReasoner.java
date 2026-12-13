package org.modalowl;

import java.util.*;
import org.semanticweb.owlapi.model.*;
import org.semanticweb.owlapi.reasoner.*;
import org.semanticweb.owlapi.reasoner.impl.*;
import org.semanticweb.owlapi.util.OWLObjectVisitorAdapter;
import org.semanticweb.owlapi.util.OWLObjectWalker;
import static org.modalowl.Compiler.DF;

/** Additional OWLAPI services, reduced to necessary inclusions and actual
 * memberships. No auxiliary class or property is added to the editor. */
abstract class PropertyReasoner extends ClassReasonerBase {
    private final Map<OWLAxiom,Boolean> properties = new HashMap<>();
    private PropertyHierarchy<OWLObjectPropertyExpression> objects;
    private PropertyHierarchy<OWLDataProperty> data;
    private Set<OWLLiteral> literals;

    PropertyReasoner(OWLOntology o, OWLReasonerConfiguration config, BufferingMode mode) { super(o,config,mode); }

    abstract void checkQuery(OWLObject q);
    abstract boolean impossible(OWLClassExpression witness, OWLAxiom... definitions);

    void clearProperties() {
        properties.clear();
        objects = null;
        data = null;
        literals = null;
    }

    private static IRI fresh() { return IRI.create("urn:modalowl:probe:" + UUID.randomUUID()); }

    // X is a fresh class. A violating chain can put just its endpoint in
    // X. Conversely a witness in X gives an endpoint missing from sup.
    private boolean chain(List<OWLObjectPropertyExpression> chain, OWLObjectPropertyExpression sup) {
        if (sup.isOWLTopObjectProperty() || chain.stream().anyMatch(OWLPropertyExpression::isOWLBottomObjectProperty))
            return true;
        OWLClass x = DF.getOWLClass(fresh());
        OWLClassExpression path = x;
        for (int i = chain.size()-1; i >= 0; i--) path = DF.getOWLObjectSomeValuesFrom(chain.get(i),path);
        return impossible(DF.getOWLObjectIntersectionOf(path,Compiler.not(DF.getOWLObjectSomeValuesFrom(sup,x))));
    }

    private boolean included(OWLObjectPropertyExpression p, OWLObjectPropertyExpression q) {
        return p.equals(q) || properties.computeIfAbsent(DF.getOWLSubObjectPropertyOfAxiom(p,q),
            key -> chain(Collections.singletonList(p),q));
    }

    // A fresh subproperty can consist of one violating edge at one world
    // and be empty everywhere else. This works for data values too, even
    // if no literal in the ontology names the value.
    private boolean disjoint(OWLObjectPropertyExpression p, OWLObjectPropertyExpression q) {
        if (p.isOWLBottomObjectProperty() || q.isOWLBottomObjectProperty()) return true;
        if (p.equals(q) || q.isOWLTopObjectProperty()) return included(p,DF.getOWLBottomObjectProperty());
        if (p.isOWLTopObjectProperty()) return included(q,DF.getOWLBottomObjectProperty());
        return properties.computeIfAbsent(DF.getOWLDisjointObjectPropertiesAxiom(p,q),key -> {
            OWLObjectProperty edge = DF.getOWLObjectProperty(fresh());
            return impossible(DF.getOWLObjectSomeValuesFrom(edge,DF.getOWLThing()),
                DF.getOWLSubObjectPropertyOfAxiom(edge,p),DF.getOWLSubObjectPropertyOfAxiom(edge,q));
        });
    }

    private boolean included(OWLDataProperty p, OWLDataProperty q) {
        if (p.equals(q) || p.isOWLBottomDataProperty() || q.isOWLTopDataProperty()) return true;
        if (p.isOWLTopDataProperty()) return false;
        return properties.computeIfAbsent(DF.getOWLSubDataPropertyOfAxiom(p,q),key -> {
            OWLDataProperty edge = DF.getOWLDataProperty(fresh());
            return impossible(DF.getOWLDataSomeValuesFrom(edge,DF.getTopDatatype()),
                DF.getOWLSubDataPropertyOfAxiom(edge,p),DF.getOWLDisjointDataPropertiesAxiom(edge,q));
        });
    }

    private boolean disjoint(OWLDataProperty p, OWLDataProperty q) {
        if (p.isOWLBottomDataProperty() || q.isOWLBottomDataProperty()) return true;
        if (p.equals(q) || q.isOWLTopDataProperty()) return included(p,DF.getOWLBottomDataProperty());
        if (p.isOWLTopDataProperty()) return included(q,DF.getOWLBottomDataProperty());
        return properties.computeIfAbsent(DF.getOWLDisjointDataPropertiesAxiom(p,q),key -> {
            OWLDataProperty edge = DF.getOWLDataProperty(fresh());
            return impossible(DF.getOWLDataSomeValuesFrom(edge,DF.getTopDatatype()),
                DF.getOWLSubDataPropertyOfAxiom(edge,p),DF.getOWLSubDataPropertyOfAxiom(edge,q));
        });
    }

    private static OWLObjectPropertyExpression inverse(OWLObjectPropertyExpression p) {
        if (p.isOWLTopObjectProperty() || p.isOWLBottomObjectProperty()) return p;
        return p.getInverseProperty();
    }

    static boolean supportsProperty(AxiomType<?> t) {
        return OWLObjectPropertyAxiom.class.isAssignableFrom(t.getActualClass())
            || OWLDataPropertyAxiom.class.isAssignableFrom(t.getActualClass());
    }

    boolean propertyEntailed(OWLAxiom a) {
        checkQuery(a);
        if (a instanceof OWLSubObjectPropertyOfAxiom) {
            OWLSubObjectPropertyOfAxiom sub = (OWLSubObjectPropertyOfAxiom)a;
            return included(sub.getSubProperty(),sub.getSuperProperty());
        }
        if (a instanceof OWLSubPropertyChainOfAxiom) {
            OWLSubPropertyChainOfAxiom sub = (OWLSubPropertyChainOfAxiom)a;
            return chain(sub.getPropertyChain(),sub.getSuperProperty());
        }
        if (a instanceof OWLSubDataPropertyOfAxiom) {
            OWLSubDataPropertyOfAxiom sub = (OWLSubDataPropertyOfAxiom)a;
            return included(sub.getSubProperty().asOWLDataProperty(),sub.getSuperProperty().asOWLDataProperty());
        }
        if (a instanceof OWLSymmetricObjectPropertyAxiom) {
            OWLObjectPropertyExpression p = ((OWLSymmetricObjectPropertyAxiom)a).getProperty();
            return included(p,inverse(p));
        }
        if (a instanceof OWLAsymmetricObjectPropertyAxiom) {
            OWLObjectPropertyExpression p = ((OWLAsymmetricObjectPropertyAxiom)a).getProperty();
            return disjoint(p,inverse(p));
        }
        if (a instanceof OWLTransitiveObjectPropertyAxiom) {
            OWLObjectPropertyExpression p = ((OWLTransitiveObjectPropertyAxiom)a).getProperty();
            return chain(List.of(p,p),p);
        }
        if (a instanceof OWLReflexiveObjectPropertyAxiom)
            return chain(Collections.emptyList(),((OWLReflexiveObjectPropertyAxiom)a).getProperty());
        if (a instanceof OWLInverseObjectPropertiesAxiom)
            return isEntailed(((OWLInverseObjectPropertiesAxiom)a).asSubObjectPropertyOfAxioms());
        if (a instanceof OWLEquivalentObjectPropertiesAxiom)
            return isEntailed(((OWLEquivalentObjectPropertiesAxiom)a).asSubObjectPropertyOfAxioms());
        if (a instanceof OWLEquivalentDataPropertiesAxiom)
            return isEntailed(((OWLEquivalentDataPropertiesAxiom)a).asSubDataPropertyOfAxioms());
        if (a instanceof OWLDisjointObjectPropertiesAxiom) {
            List<OWLObjectPropertyExpression> ps = new ArrayList<>(((OWLDisjointObjectPropertiesAxiom)a).getProperties());
            for (int i = 0; i < ps.size(); i++) for (int j = 0; j < i; j++)
                if (!disjoint(ps.get(i),ps.get(j))) return false;
            return true;
        }
        if (a instanceof OWLDisjointDataPropertiesAxiom) {
            List<OWLDataPropertyExpression> ps = new ArrayList<>(((OWLDisjointDataPropertiesAxiom)a).getProperties());
            for (int i = 0; i < ps.size(); i++) for (int j = 0; j < i; j++)
                if (!disjoint(ps.get(i).asOWLDataProperty(),ps.get(j).asOWLDataProperty())) return false;
            return true;
        }
        throw new UnsupportedEntailmentTypeException(a);
    }

    private PropertyHierarchy<OWLObjectPropertyExpression> objects(OWLObjectPropertyExpression p) {
        checkQuery(p);
        if (objects == null) {
            Set<OWLObjectPropertyExpression> roles = new TreeSet<>();
            roles.add(DF.getOWLTopObjectProperty());
            roles.add(DF.getOWLBottomObjectProperty());
            for (OWLAxiom a : getReasonerAxioms()) for (OWLObjectProperty name : a.getObjectPropertiesInSignature())
                if (!Compiler.modal(name)) {
                    roles.add(name);
                    roles.add(inverse(name));
                }
            objects = new PropertyHierarchy<>(roles,this::included,this::disjoint,OWLObjectPropertyNode::new);
        }
        return objects;
    }

    private PropertyHierarchy<OWLDataProperty> data(OWLDataPropertyExpression p) {
        checkQuery(p);
        if (data == null) {
            Set<OWLDataProperty> roles = new TreeSet<>();
            roles.add(DF.getOWLTopDataProperty());
            roles.add(DF.getOWLBottomDataProperty());
            for (OWLAxiom a : getReasonerAxioms()) roles.addAll(a.getDataPropertiesInSignature());
            data = new PropertyHierarchy<>(roles,this::included,this::disjoint,OWLDataPropertyNode::new);
        }
        return data;
    }

    public Node<OWLObjectPropertyExpression> getTopObjectPropertyNode() {
        return getEquivalentObjectProperties(DF.getOWLTopObjectProperty());
    }
    public Node<OWLObjectPropertyExpression> getBottomObjectPropertyNode() {
        return getEquivalentObjectProperties(DF.getOWLBottomObjectProperty());
    }
    public synchronized NodeSet<OWLObjectPropertyExpression> getSubObjectProperties(OWLObjectPropertyExpression p, boolean direct) {
        return new OWLObjectPropertyNodeSet(objects(p).relatives(p,true,direct));
    }
    public synchronized NodeSet<OWLObjectPropertyExpression> getSuperObjectProperties(OWLObjectPropertyExpression p, boolean direct) {
        return new OWLObjectPropertyNodeSet(objects(p).relatives(p,false,direct));
    }
    public synchronized Node<OWLObjectPropertyExpression> getEquivalentObjectProperties(OWLObjectPropertyExpression p) {
        return objects(p).equivalents(p);
    }
    public synchronized NodeSet<OWLObjectPropertyExpression> getDisjointObjectProperties(OWLObjectPropertyExpression p) {
        return new OWLObjectPropertyNodeSet(objects(p).disjoints(p));
    }
    public Node<OWLObjectPropertyExpression> getInverseObjectProperties(OWLObjectPropertyExpression p) {
        return getEquivalentObjectProperties(inverse(p));
    }

    public Node<OWLDataProperty> getTopDataPropertyNode() { return getEquivalentDataProperties(DF.getOWLTopDataProperty()); }
    public Node<OWLDataProperty> getBottomDataPropertyNode() { return getEquivalentDataProperties(DF.getOWLBottomDataProperty()); }
    public synchronized NodeSet<OWLDataProperty> getSubDataProperties(OWLDataProperty p, boolean direct) {
        return new OWLDataPropertyNodeSet(data(p).relatives(p,true,direct));
    }
    public synchronized NodeSet<OWLDataProperty> getSuperDataProperties(OWLDataProperty p, boolean direct) {
        return new OWLDataPropertyNodeSet(data(p).relatives(p,false,direct));
    }
    public synchronized Node<OWLDataProperty> getEquivalentDataProperties(OWLDataProperty p) {
        return data(p).equivalents(p);
    }
    public synchronized NodeSet<OWLDataProperty> getDisjointDataProperties(OWLDataPropertyExpression p) {
        return new OWLDataPropertyNodeSet(data(p).disjoints(p.asOWLDataProperty()));
    }

    private NodeSet<OWLClass> domains(OWLClassExpression subject, boolean direct) {
        Node<OWLClass> eq = getEquivalentClasses(subject);
        if (direct && !eq.getEntities().isEmpty()) return new OWLClassNodeSet(eq);
        OWLClassNodeSet result = new OWLClassNodeSet(getSuperClasses(subject,direct).getNodes());
        if (!eq.getEntities().isEmpty()) result.addNode(eq);
        return result;
    }

    public synchronized NodeSet<OWLClass> getObjectPropertyDomains(OWLObjectPropertyExpression p, boolean direct) {
        return domains(DF.getOWLObjectSomeValuesFrom(p,DF.getOWLThing()),direct);
    }
    public NodeSet<OWLClass> getObjectPropertyRanges(OWLObjectPropertyExpression p, boolean direct) {
        return getObjectPropertyDomains(inverse(p),direct);
    }
    public synchronized NodeSet<OWLClass> getDataPropertyDomains(OWLDataProperty p, boolean direct) {
        return domains(p.isOWLTopDataProperty() ? DF.getOWLThing() : DF.getOWLDataSomeValuesFrom(p,DF.getTopDatatype()),direct);
    }
    public synchronized NodeSet<OWLClass> getDisjointClasses(OWLClassExpression c) {
        OWLClassExpression opposite = Compiler.not(c);
        OWLClassNodeSet result = new OWLClassNodeSet(getSubClasses(opposite,false).getNodes());
        Node<OWLClass> eq = getEquivalentClasses(opposite);
        if (!eq.getEntities().isEmpty()) result.addNode(eq);
        return result;
    }
    public NodeSet<OWLNamedIndividual> getObjectPropertyValues(OWLNamedIndividual a, OWLObjectPropertyExpression p) {
        return getInstances(DF.getOWLObjectHasValue(inverse(p),a),false);
    }
    public NodeSet<OWLNamedIndividual> getDifferentIndividuals(OWLNamedIndividual a) {
        return getInstances(Compiler.not(DF.getOWLObjectOneOf(a)),false);
    }
    public synchronized Set<OWLLiteral> getDataPropertyValues(OWLNamedIndividual a, OWLDataProperty p) {
        checkQuery(p);
        checkQuery(a);
        if (literals == null) {
            literals = new HashSet<>();
            new OWLObjectWalker<>(new ArrayList<>(getReasonerAxioms())).walkStructure(new OWLObjectVisitorAdapter() {
                @Override public void visit(OWLLiteral value) { literals.add(value); }
            });
        }
        Set<OWLLiteral> values = new HashSet<>();
        for (OWLLiteral value : literals)
            if (p.isOWLTopDataProperty() || isEntailed(DF.getOWLDataPropertyAssertionAxiom(p,a,value))) values.add(value);
        return values;
    }
}
