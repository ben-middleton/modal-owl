package org.modalowl;

import java.util.*;
import org.semanticweb.owlapi.model.*;
import org.semanticweb.owlapi.reasoner.*;
import static org.modalowl.IntegrationTest.*;

final class PropertyTest {
    static void run() throws Exception {
        keysAndDatatypes();
        OWLOntologyManager manager = manager();
        OWLObjectProperty p = df.getOWLObjectProperty(IRI.create(BASE+"p"));
        OWLObjectProperty q = df.getOWLObjectProperty(IRI.create(BASE+"q"));
        OWLObjectProperty t = df.getOWLObjectProperty(IRI.create(BASE+"t"));
        OWLDataProperty d = df.getOWLDataProperty(IRI.create(BASE+"d"));
        OWLDataProperty e = df.getOWLDataProperty(IRI.create(BASE+"e"));
        OWLDataProperty f = df.getOWLDataProperty(IRI.create(BASE+"f"));
        OWLNamedIndividual a = df.getOWLNamedIndividual(IRI.create(BASE+"a"));
        OWLNamedIndividual b = df.getOWLNamedIndividual(IRI.create(BASE+"b"));
        OWLClass c = cls("C"), n = cls("N");
        OWLAxiom symmetry = df.getOWLSymmetricObjectPropertyAxiom(p);
        OWLAxiom inclusion = df.getOWLSubObjectPropertyOfAxiom(p,q);
        OWLAxiom value = df.getOWLDataPropertyAssertionAxiom(d,a,3);
        OWLOntology o = manager.createOntology(Set.of(symmetry,inclusion,df.getOWLTransitiveObjectPropertyAxiom(q),
            df.getOWLDisjointObjectPropertiesAxiom(p,t),df.getOWLObjectPropertyDomainAxiom(p,necessary(c)),
            df.getOWLSubDataPropertyOfAxiom(d,e),df.getOWLDisjointDataPropertiesAxiom(e,f),
            df.getOWLDataPropertyDomainAxiom(d,c),df.getOWLDisjointClassesAxiom(c,n),
            df.getOWLObjectPropertyAssertionAxiom(p,a,b),df.getOWLDifferentIndividualsAxiom(a,b),value));
        OWLReasoner r = new ReasonerInfo.Factory().createNonBufferingReasoner(o);
        try {
            require(r.isConsistent(),"modal property test consistency");
            require(r.isEntailed(symmetry) && !r.isEntailed(df.getOWLSymmetricObjectPropertyAxiom(q)),"symmetry query");
            require(r.isEntailed(df.getOWLSubPropertyChainOfAxiom(List.of(p,p),q)),"chain query");
            require(r.isEntailed(df.getOWLTransitiveObjectPropertyAxiom(q)),"transitive query");
            require(!r.isEntailed(df.getOWLReflexiveObjectPropertyAxiom(q)),"no reflexivity");
            require(r.getInverseObjectProperties(p).contains(p),"self-inverse");
            require(r.getSuperObjectProperties(p,true).containsEntity(q),"direct superproperty");
            require(r.getSubObjectProperties(q,true).containsEntity(p),"direct subproperty");
            require(!r.getSubObjectProperties(q,true).containsEntity(df.getOWLBottomObjectProperty()),"direct role filter");
            require(r.getDisjointObjectProperties(p).containsEntity(t),"property disjointness");
            require(!r.getEquivalentObjectProperties(t).contains(p),"distinct properties");
            require(!r.getTopObjectPropertyNode().contains(q),"not universal");
            require(r.getObjectPropertyValues(b,p).containsEntity(a),"symmetry gives actual values");
            require(r.getDifferentIndividuals(a).containsEntity(b),"inequality");
            require(r.getObjectPropertyDomains(p,true).containsEntity(c),"box domain");
            require(r.getObjectPropertyRanges(p,true).containsEntity(c),"inverse domain");
            require(r.getDisjointClasses(c).containsEntity(n),"class disjointness");
            require(r.getSuperDataProperties(d,true).containsEntity(e),"data inclusion");
            require(r.getSubDataProperties(e,true).containsEntity(d),"data subproperty");
            require(r.getDisjointDataProperties(d).containsEntity(f),"data disjointness");
            require(r.getDataPropertyDomains(d,true).containsEntity(c),"data domain");
            require(r.getDataPropertyValues(a,e).equals(Set.of(df.getOWLLiteral(3))),"inherited actual data value");
            manager.removeAxiom(o,value);
            require(r.getDataPropertyValues(a,e).isEmpty(),"no stale values");
            manager.removeAxiom(o,symmetry);
            require(!r.getObjectPropertyValues(b,p).containsEntity(a) && !r.isEntailed(symmetry),"no stale symmetry");
            manager.addAxiom(o,df.getOWLObjectPropertyRangeAxiom(t,df.getOWLObjectIntersectionOf(
                possible(c),necessary(n))));
            require(r.getBottomObjectPropertyNode().contains(t),"modal contradiction makes a role empty");
        } finally { r.dispose(); }
    }

    private static void keysAndDatatypes() throws Exception {
        OWLOntologyManager m = manager();
        OWLObjectProperty p = df.getOWLObjectProperty(IRI.create(BASE+"registeredTo"));
        OWLDataProperty d = df.getOWLDataProperty(IRI.create(BASE+"code"));
        OWLClass c = cls("Member");
        OWLDatatype numbers = df.getOWLDatatype(IRI.create(BASE+"Codes"));
        OWLDataRange values = df.getOWLDataOneOf(df.getOWLLiteral(1),df.getOWLLiteral(2));
        OWLDatatypeDefinitionAxiom definition = df.getOWLDatatypeDefinitionAxiom(numbers,values);
        OWLHasKeyAxiom key = df.getOWLHasKeyAxiom(c,p,d);
        OWLOntology o = m.createOntology(Set.of(key,definition,df.getOWLDataPropertyRangeAxiom(d,numbers)));
        OWLReasoner r = ModalOWL.reasonerFactory().createNonBufferingReasoner(o);
        try {
            for (AxiomType<?> type : AxiomType.AXIOM_TYPES)
                if (type.isLogical() && !type.equals(AxiomType.SWRL_RULE))
                    require(r.isEntailmentCheckingSupported(type),"missing DL entailment type " + type);
            require(r.isEntailed(key),"explicit composite key");
            require(r.isEntailed(df.getOWLHasKeyAxiom(necessary(c),p,d)),"inferred key on a subclass");
            require(!r.isEntailed(df.getOWLHasKeyAxiom(possible(c),p,d)),"key class may vary across worlds");
            require(!r.isEntailed(df.getOWLHasKeyAxiom(c,p)),"object component alone is insufficient");
            require(!r.isEntailed(df.getOWLHasKeyAxiom(c,d)),"data component alone is insufficient");
            require(r.isEntailed(definition),"explicit datatype definition");
            require(r.isEntailed(df.getOWLDatatypeDefinitionAxiom(numbers,df.getOWLDataUnionOf(
                df.getOWLDataOneOf(df.getOWLLiteral(1)),df.getOWLDataOneOf(df.getOWLLiteral(2))))),
                "equivalent datatype definition");
            require(!r.isEntailed(df.getOWLDatatypeDefinitionAxiom(numbers,df.getIntegerOWLDatatype())),
                "larger data range");
            m.removeAxiom(o,key);
            require(!r.isEntailed(key),"fresh key counterexample with restricted data values");
            m.addAxiom(o,df.getOWLInverseFunctionalObjectPropertyAxiom(p));
            require(r.isEntailed(df.getOWLHasKeyAxiom(possible(c),p)),"inverse functionality implies a key");
        } finally { r.dispose(); }

        OWLNamedIndividual a = df.getOWLNamedIndividual(IRI.create(BASE+"uniqueHere"));
        OWLClassExpression singleton = df.getOWLObjectAllValuesFrom(df.getOWLTopObjectProperty(),
            df.getOWLObjectOneOf(a));
        o = m.createOntology(Set.of(df.getOWLClassAssertionAxiom(singleton,a)));
        r = ModalOWL.reasonerFactory().createNonBufferingReasoner(o);
        try {
            require(!r.isEntailed(key),"a key may fail outside the singleton point");
            m.addAxiom(o,df.getOWLClassAssertionAxiom(necessary(df.getOWLObjectUnionOf(
                df.getOWLObjectComplementOf(df.getOWLThing()),singleton)),a));
            require(!r.isEntailed(key),"a guarded singleton condition leaves worlds without a unconstrained");
            OWLAxiom required = df.getOWLClassAssertionAxiom(necessary(singleton),a);
            m.addAxiom(o,required);
            require(r.isEntailed(key),"unconditional necessity requires a at every singleton world");
            m.removeAxiom(o,required);
            m.addAxiom(o,df.getOWLSubClassOfAxiom(df.getOWLThing(),
                df.getOWLObjectSomeValuesFrom(df.getOWLTopObjectProperty(),df.getOWLObjectOneOf(a))));
            require(r.isEntailed(key),"an everywhere singleton forces every key");
        } finally { r.dispose(); }
    }
}
