package org.modalowl;

import java.util.*;
import org.semanticweb.owlapi.model.*;
import org.semanticweb.owlapi.reasoner.*;
import static org.modalowl.IntegrationTest.*;

final class AnonymousTest {
    static void run() throws Exception {
        OWLClass a = cls("A"), b = cls("B");
        OWLAnonymousIndividual x = df.getOWLAnonymousIndividual("x");
        OWLAnonymousIndividual y = df.getOWLAnonymousIndividual("y");
        OWLAnonymousIndividual z = df.getOWLAnonymousIndividual("z");
        OWLNamedIndividual p = df.getOWLNamedIndividual(IRI.create(BASE+"p"));
        OWLObjectProperty r = df.getOWLObjectProperty(IRI.create(BASE+"r"));
        OWLOntologyManager m = manager();
        OWLOntology first = m.createOntology(IRI.create(BASE+"first"));
        OWLOntology second = m.createOntology(IRI.create(BASE+"second"));
        OWLOntology root = m.createOntology(Set.of(df.getOWLDisjointClassesAxiom(a,b)));
        for (OWLOntology part : List.of(first,second)) {
            m.applyChange(new AddImport(root,df.getOWLImportsDeclaration(part.getOntologyID().getOntologyIRI().get())));
            m.addAxiom(part,df.getOWLObjectPropertyAssertionAxiom(r,p,x));
        }
        m.addAxiom(first,df.getOWLClassAssertionAxiom(necessary(a),x));
        m.addAxiom(second,df.getOWLClassAssertionAxiom(b,x));
        OWLReasoner engine = ModalOWL.reasonerFactory().createReasoner(root);
        try {
            require(engine.isConsistent(),"same blank node ID in separate imports");
            require(engine.isEntailed(df.getOWLClassAssertionAxiom(df.getOWLObjectMinCardinality(2,r),p)),
                "disjoint imported witnesses must be distinct");
            require(engine.isEntailed(Set.of(df.getOWLObjectPropertyAssertionAxiom(r,p,z),
                df.getOWLClassAssertionAxiom(necessary(a),z))),"shared query witness");
            require(!engine.isEntailed(Set.of(df.getOWLObjectPropertyAssertionAxiom(r,p,z),
                df.getOWLClassAssertionAxiom(a,z),df.getOWLClassAssertionAxiom(b,z))),
                "two witnesses cannot satisfy a query for one shared object");
            require(engine.isEntailed(df.getOWLClassAssertionAxiom(b,y)),"anonymous existential query");
            m.addAxiom(first,df.getOWLClassAssertionAxiom(b,x));
            require(engine.isConsistent(),"buffered blank node change");
            engine.flush();
            require(!engine.isConsistent(),"same blank node ID inside one document");
        } finally { engine.dispose(); }

        OWLOntology tree = m.createOntology(Set.of(df.getOWLObjectPropertyAssertionAxiom(r,p,x),
            df.getOWLObjectPropertyAssertionAxiom(r,y,x),df.getOWLObjectPropertyAssertionAxiom(r,y,z),
            df.getOWLClassAssertionAxiom(necessary(a),z)));
        engine = ModalOWL.reasonerFactory().createReasoner(tree);
        try {
            OWLClassExpression branch = df.getOWLObjectSomeValuesFrom(r,df.getOWLObjectSomeValuesFrom(
                r.getInverseProperty(),df.getOWLObjectSomeValuesFrom(r,a)));
            require(engine.isEntailed(df.getOWLClassAssertionAxiom(branch,p)),"inverses in an anonymous tree");
        } finally { engine.dispose(); }
        String error = rejected(df.getOWLObjectPropertyAssertionAxiom(r,x,y),
            df.getOWLObjectPropertyAssertionAxiom(r,y,z),df.getOWLObjectPropertyAssertionAxiom(r,x,z));
        require(error.contains("forest"),error);
        rejected(df.getOWLSubClassOfAxiom(a,possible(df.getOWLObjectOneOf(x))));
        rejected(df.getOWLNegativeObjectPropertyAssertionAxiom(r,p,x));
    }
}
