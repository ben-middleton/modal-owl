# ModalOWL

ModalOWL ships two reasoners in one Protégé Desktop plugin. Both are also available on the command line and through the OWLAPI.

| Protégé reasoner | Language | Accessibility | Combined complexity | CLI | Paper |
| --- | --- | --- | --- | --- | --- |
| **Modal EL** | [OWL 2 EL](https://www.w3.org/TR/owl2-profiles/#OWL_2_EL) with `possibly` | S4, reflexive and transitive | P-complete for consistency, satisfiability, subsumption and instance checking<br>FP-complete for classification | `--el` | [EL subsumption and property ranges](formal-results/papers/modal-el/adding-a-possibility-operator-to-el.pdf) |
| **Modal DL** | [OWL 2 DL](https://www.w3.org/TR/owl2-syntax/) with `possibly` and `necessarily` | S5, reflexive, transitive and symmetric | N2ExpTime-complete for consistency and satisfiability<br>co-N2ExpTime-complete for subsumption and instance checking<br>FP<sup>N2ExpTime</sup><sub>∥</sub>-complete for classification | `--dl` (default) | [DL reasoning and complexity](formal-results/papers/modal-dl/modal-dl-s5.pdf) |

Both rows assume [varying domains](#individual-names-and-varying-domains). [Modal EL](#modal-el) uses the expanded range check. [Modal DL](#modal-dl) assumes regular role hierarchies and, for unary datatypes, the paper’s capacity condition. When role automata can be built in polynomial time, NExpTime replaces N2ExpTime throughout the DL row. The symbol ∥ denotes parallel oracle queries.

Classification returns all entailed inclusions between the requested named classes. FP is the class of functions computable in polynomial time. The classification bounds use logspace metric reductions for Modal EL and polynomial-time metric reductions for Modal DL.

Both reasoners distinguish facts at the actual world from laws that hold at every accessible world. The choice of reasoner can change the answer even when an ontology uses only EL constructors and possibility.

Each paper has its own directory containing the PDF and LaTeX source. See [building the papers](formal-results/README.md#building-the-papers) for the commands and [Lean verification](formal-results/README.md) for the proofs.

## Try it

Build with Python 3, Rust and Cargo, a JDK supporting `javac --release 11` and Protégé Desktop 5.6.1 with its OWLAPI and [HermiT](https://www.uni-ulm.de/en/in/institute-of-artificial-intelligence/research/software/hermit/) bundles. The build looks in `/Applications/Protégé.app/Contents` on macOS. For other locations, set `PROTEGE_HOME` to the directory containing `bundles/` and `plugins/`.

<a id="build-and-try-it"></a>

```sh
python3 protege/build.py
./modalowl --el subclass examples/actual.omn Child 'possibly (Adult and possibly Child)'  # false
./modalowl --dl subclass examples/actual.omn Child 'possibly (Adult and possibly Child)'  # true
```

Run the build once after cloning. It creates `protege/build/modalowl.jar` for both reasoners and the classpath used by `./modalowl`. Git ignores the generated files in `protege/build/` and `target/`. Keep any plugin backups outside those directories.

In [this ontology](examples/actual.omn) every child could be an adult. In S5, the world in which the child is an adult can see the original world, so the individual there could be a child. In S4, there may be no way back.

Use Modal DL for necessity, negation, unions, universal restrictions, qualified cardinalities, inverse and symmetric properties, and other DL constructs.

```sh
./modalowl consistent examples/crew.omn                                         # true
./modalowl instance examples/crew.ttl sky 'necessarily (Pilot or Navigator)'   # true
./modalowl instance examples/crew.omn sky 'necessarily Pilot'                  # false
./modalowl instance examples/crew.omn sky 'necessarily possibly Pilot'         # true
./modalowl instance examples/crew.ttl lee 'worksWith value sky'                # true
./modalowl instance examples/crew.ttl lee 'necessarily (worksWith value sky)'  # false
```

In the crew ontology ([Manchester](examples/crew.omn) · [Turtle](examples/crew.ttl)), Sky is currently a navigator and could be a pilot. The two classes are disjoint. Sky belongs to `Qualified`, defined as `necessarily (Pilot or Navigator)` via the class `Crew`. The role can change even though membership in the union is necessary. S5 also guarantees that the possibility of being a pilot persists at every accessible world.

The ontology declares `worksWith` symmetric. The asserted edge from Sky to Lee implies a reverse edge at the actual world. The symmetry law applies everywhere, while the edge itself can be absent elsewhere.

## Protégé Desktop

1. Copy `protege/build/modalowl.jar` into Protégé’s `plugins/` directory, replacing any older ModalOWL bundle. Restart Protégé. The JAR contains the native EL engine for the build machine’s OS and CPU. Build once per target platform.
2. Open a Manchester, Turtle or RDF/XML document using **File → Open…**. The plugin also handles imports resolved through the ontology catalog.
3. Select **Reasoner → Modal EL** or **Reasoner → Modal DL**, then **Reasoner → Start reasoner**. Both choices use the same document formats and editors. Modal EL reports a profile error if the ontology uses `necessarily` or other constructs outside its fragment.
4. Under **Entities → Classes**, use **+** beside **SubClass Of** or **Equivalent To**. Try `possibly Adult` with either reasoner. With Modal DL the editor also accepts `necessarily (Pilot or Navigator)` and `possibly (Pilot and (worksWith exactly 1 Pilot))`. For a complex left side, use **General class axioms**, for example `possibly Pilot SubClassOf necessarily possibly Pilot`.
5. Synchronize the reasoner after edits. Saving in any of the three formats writes the public modal syntax. Turtle exports use the OWLAPI layout, with sections for classes, properties and individuals, inline expressions and compact lists.

The [desktop test notes](protege/TESTING.md) walk through DL Query, the inferred property tree and editing with the [library](examples/library.omn) and [gallery](examples/gallery.omn) ontologies.

## Command-line reference

Place `--el` or `--dl` before the command. Omitting the flag selects Modal DL. The reasoner stays fixed for the entire imports closure and query.

| Command after `./modalowl` | Result |
| --- | --- |
| `consistent FILE` | Whether the ontology has a model |
| `satisfiable FILE C` | Whether `C` can have an instance at the actual world of some model |
| `instance FILE a C` | Whether every model satisfies `C(a)` at its actual world |
| `subclass FILE X Y` | Whether `X` is contained in `Y` at **every** accessible world in every model |
| `classify FILE` | All entailed inclusions between named classes, including reflexive pairs and both directions of equivalences |

Quote Manchester expressions containing spaces or braces. An ambiguous short name can be written as a full IRI in angle brackets. A `false` entailment answer means a counterexample exists. For inconsistent ontologies `consistent` returns `false` and other commands return `inconsistent`. Input errors are reported on standard error with a nonzero exit status.

The weather example ([Manchester](examples/weather.omn) · [Turtle](examples/weather.ttl)) has `Storm SubClassOf WeatherEvent` and `ForecastedStorm SubClassOf possibly Storm`. The storm witness is also a weather event, so the forecast implies a possible weather event. Being a weather event at the point of the forecast is a stronger conclusion.

```sh
./modalowl subclass examples/weather.omn 'possibly Storm' 'possibly WeatherEvent'  # true
./modalowl subclass examples/weather.ttl ForecastedStorm PossibleWeatherEvent      # true
./modalowl subclass examples/weather.ttl ForecastedStorm WeatherEvent              # false
./modalowl subclass examples/weather.ttl 'possibly Storm' 'necessarily possibly Storm'  # true
./modalowl classify examples/weather.ttl
```

## Syntax and semantics

### Class expressions

Modal EL accepts `possibly` wherever its profile permits a class expression. Modal DL accepts `possibly` and `necessarily` wherever OWL 2 DL permits a class expression, including in domains, object property ranges, assertions, keys and other modal expressions. Both operators bind more tightly than `and` or `or` in [Manchester syntax](https://www.w3.org/TR/owl2-manchester-syntax/).

In older Manchester files and queries, change the operator `possible` to `possibly` and `necessary` to `necessarily`. Leave entity names, quoted text and RDF predicates unchanged.

| Expression | Meaning for an object at a world |
| --- | --- |
| `possibly A and B` | The object is currently a `B` and can be an `A`. |
| `possibly (A and B)` | It is both an `A` and a `B` in a single accessible world. |
| `possibly A and possibly B` | It satisfies each class somewhere. The witnesses may be different worlds. |
| `necessarily (A or B)` | It satisfies at least one of the two classes at every accessible world. |
| `necessarily not A` | It cannot be an `A`. It may be absent at some worlds. |
| `possibly (not owl:Thing)` | It is present here and can be absent at another world. |

In [RDF](https://www.w3.org/TR/owl2-mapping-to-rdf/), each modal expression is a class blank node with exactly one operand. The extension predicates are `http://www.w3.org/2002/07/owl#possibilityOf` and `http://www.w3.org/2002/07/owl#necessityOf`. They require a modal-aware parser.

```turtle
@prefix : <https://example.org/crew#> .
@prefix owl: <http://www.w3.org/2002/07/owl#> .

:Qualified owl:equivalentClass [ a owl:Class ; owl:necessityOf :Crew ] .
:sky a [ a owl:Class ; owl:possibilityOf :Pilot ] .
```

### Individual names and varying domains

Both reasoners give every world a nonempty object domain. Classes, properties and object domains can vary. Data values and the datatype map are shared. **Every individual name denotes an object at the actual world.** This includes names in imports, declarations, laws and the current query. The same object can be absent at other worlds.

Names are rigid. Two names can denote the same object, and then they always agree about where it exists. Equality compares identities, so `a = a` holds even at a world where `{a}` is empty. The nominal `{a}` contains just that object wherever it exists. The class `owl:topObjectProperty some {a}` contains the entire local domain when `a` is present and is empty otherwise.

Use `owl:sameAs` in RDF to assert that two names have the same identity. Both reasoners reject `owl:sameAs` as the property in a class restriction. To select the object named `a` use `{a}`. Because both names must exist at the actual world, even the one-way inclusion `{a} SubClassOf {b}` forces their identities to coincide.

In the [station example](examples/presence.omn) ([Turtle](examples/presence.ttl)), the station can exist without the lab. The lab must exist at the actual world. The class `WithoutLab` can therefore have an instance elsewhere even though it is unsatisfiable here. Both reasoners distinguish these cases. The last query also uses Modal DL's `necessarily` operator.

```sh
./modalowl --el instance examples/presence.omn station 'owl:topObjectProperty some {lab}'  # true
./modalowl --dl satisfiable examples/presence.ttl WithoutLab                             # false
./modalowl --el subclass examples/presence.omn WithoutLab owl:Nothing                    # false
./modalowl --dl instance examples/presence.omn station 'necessarily (owl:topObjectProperty some {lab})'  # false
```

To require `lab` to exist at every accessible world, add `owl:Thing SubClassOf owl:topObjectProperty some {lab}`. This would make the station example inconsistent. Adding this law for each name recovers the earlier convention that all names persist. Unnamed objects can still come and go.

### Modal operators

Both reasoners use reflexive and transitive accessibility. Modal DL also requires symmetry, so every world reachable from the actual world sees the same collection of worlds.

In **Modal DL**, `owl:Thing` is the set of objects present at a world. **Negation takes the complement in the union of all the worlds’ domains.** For example, if the actual domain is `{station, lab}` and the other domain is `{station}`, then `not owl:Thing` contains the lab at the other world.

`possibly C` tests whether the same object satisfies `C` in some accessible world. `necessarily C` tests every accessible world. Both operators evaluate `C` even where the object is absent. Inclusions compare only objects present at the world being checked, and satisfiability requires a present witness at the actual world.

```sh
./modalowl --dl satisfiable examples/weather.omn 'not owl:Thing'              # false
./modalowl --dl satisfiable examples/weather.omn 'possibly (not owl:Thing)'   # true
./modalowl --dl instance examples/presence.omn lab 'possibly (not owl:Thing)' # true
./modalowl --dl instance examples/presence.ttl lab 'necessarily Module'        # false
```

In Protégé, `not owl:Thing` and `owl:Nothing` are equivalent on present objects. You can still distinguish them inside a modality. For example, `possibly (not owl:Thing)` can have instances, while `possibly owl:Nothing` is always empty. Defining a named class `Absent EquivalentTo not owl:Thing` also makes `possibly Absent` empty, since named classes contain only present objects.

To distinguish an object that exists without being a `Module` from one that is absent, use `possibly (owl:Thing and not Module)`. To require every object to persist, add `owl:Thing SubClassOf necessarily owl:Thing`.

The following laws hold for local class comparisons in Modal DL.

| Law | Entailment or equivalence |
| --- | --- |
| Duality | `necessarily C ≡ not possibly not C` |
| Reflexivity | `necessarily C ⊑ C ⊑ possibly C` |
| Repetition | `possibly possibly C ≡ possibly C` and `necessarily necessarily C ≡ necessarily C` |
| S5 | `necessarily possibly C ≡ possibly C` and `possibly necessarily C ≡ necessarily C` |
| Rigid identity | `possibly {a} ≡ {a}` and `necessarily {a} ≡ {a} and necessarily owl:Thing` |

Class inclusions, equivalences, disjointness, property laws, keys and datatype definitions hold in every accessible world. The [OWL 2 DL global restrictions](https://www.w3.org/TR/owl2-syntax/#Global_Restrictions_on_Axioms_in_OWL_2_DL) still apply. For example, a symmetric role can occur in a qualified count if simple, while a transitive role cannot. The reasoner checks the imports closure and query expressions and reports profile violations. SWRL rules are outside the profile. The [DL paper, §5](formal-results/papers/modal-dl/modal-dl-s5.pdf#page=9) specifies the regularity condition on role chains used for the complexity bounds.

## ABox semantics

The **ABox** describes individual objects. ModalOWL evaluates class assertions and all positive and negative property assertions together at one world, called the **actual world**. Imported assertions apply at that same world. Ordinary facts can vary across worlds. An assertion that contains `possibly` or `necessarily` can constrain other worlds through the operator.

### Class assertions

In the [Child and Adult example](examples/actual.ttl) ([Manchester syntax](examples/actual.omn)), `:p a :Child .` says that `p` is a child at the actual world. The law `Child SubClassOf possibly Adult` requires a world where that same individual is an adult. Since `Child` and `Adult` are disjoint, this must be another accessible world.

```sh
./modalowl instance examples/actual.omn p Child              # true
./modalowl instance examples/actual.omn p Adult              # false
./modalowl instance examples/actual.omn p 'possibly Adult'   # true
./modalowl instance examples/actual.omn p 'necessarily Child'  # false
./modalowl subclass examples/actual.omn '{p}' Child          # false
```

The last query asks whether `p` must be a child in every accessible world **where `p` exists**. Adding `{p} SubClassOf Child` to the example would make it inconsistent because the law would also apply in the world where `p` is an adult.

### Object and data property assertions

The [train example](examples/properties.omn) uses all four kinds of property assertion. Each entry in the Manchester `Facts:` list has `train` as its subject.

| Assertion | Manchester fact | Meaning at the actual world |
| --- | --- | --- |
| Positive object property | `:at :north` | The train is at North. |
| Negative object property | `not :at :south` | There is no `at` edge from the train to South. |
| Positive data property | `:platform 1` | The train has platform number 1. |
| Negative data property | `not :platform 2` | The train cannot have platform number 2 here. |

The train also has type `possibly (AtSouth and (platform value 2))`. Both conditions must hold together in some accessible world. Each negative fact rules out only the specified edge at the actual world. The separate rule for names ensures the endpoints of an object property assertion exist there.

```sh
./modalowl consistent examples/properties.omn                                      # true
./modalowl instance examples/properties.omn train 'at value north'                  # true
./modalowl subclass examples/properties.omn '{train}' 'at value north'              # false
./modalowl satisfiable examples/properties.omn '{train} and (platform value 2)'     # false
./modalowl instance examples/properties.omn train 'possibly (platform value 2)'     # true
```

Under the open-world assumption, a missing fact can be unknown. To check a positive assertion, use `instance` with a `value` restriction. To check a negative assertion, ask whether the individual could have that value at the actual world. A `false` answer to the `satisfiable` query above establishes the denial. A `false` answer to an `instance` query alone would leave that question open.

### Necessary facts and keys

The inclusion `{a} SubClassOf C` requires membership wherever `a` is present. In Modal DL this is equivalent to asserting `necessarily (not owl:Thing or C)` about `a`. An assertion of `necessarily C` also tests `C` where `a` is absent. For a named class such as `Module` this requires `a` to persist.

For example, `{train} SubClassOf at value north` requires a North edge wherever the train exists. This also requires North to exist at each such world. The axiom `{train} and (platform value 2) SubClassOf owl:Nothing` forbids platform 2 throughout those worlds. Both requirements include the actual world by reflexivity.

**Keys remain necessary.** A key compares present named subjects within each accessible world. A shared object value must also be present and named there. If two names satisfy a key's conditions in any one world, they denote the same object everywhere because names are rigid. Values asserted at the actual world need not be present together in another world. Individual equalities and inequalities also hold throughout the accessible worlds.

## How reasoning works

Both engines [represent local domains](formal-results/local-domains.md) with a private class. It records which objects exist at a world. The engines keep this information separate from rigid identity and omit private symbols from the class hierarchy.

### Modal EL

The [EL compiler](protege/src/main/java/org/modalowl/ElCompiler.java) checks the profile and sends the imports closure and queries to the bundled [Rust classifier](src/modal.rs). It checks the chain-range condition after expanding equivalent object properties into mutual inclusions. Every range inherited by the head of a property chain must also be inherited by its last property.

S4 permits an accessible world to have fewer reachable worlds than the actual one. The classifier uses saturation to propagate the consequences of possibility, keeping separate tests for the actual facts and for necessary inclusions. The [Modal EL paper](formal-results/papers/modal-el/adding-a-possibility-operator-to-el.pdf) ([LaTeX](formal-results/papers/modal-el/adding-a-possibility-operator-to-el.tex)) proves P-completeness for the four decision problems and FP-completeness for classification under the range condition. [Appendix B](formal-results/papers/modal-el/adding-a-possibility-operator-to-el.pdf#page=26) shows how a single hierarchy encodes the entire output of any polynomial-time computation. See the [EL verification](formal-results/README.md#original-owl-2-el-and-s4-result) for the assumptions and query bounds.

### Modal DL

The [compiler](protege/src/main/java/org/modalowl/Compiler.java) translates modal expressions to ordinary OWL 2 DL queries. The [S5 decision procedure](protege/src/main/java/org/modalowl/S5.java) uses [HermiT](protege/src/main/java/org/modalowl/LocalDl.java) for the local consistency checks.

When the laws and query permit it, a fresh reflexive, symmetric, transitive counterpart property implements `possibly` with `some` and `necessarily` with `only`. The property never enters a count or a self restriction. This is sufficient for many ontologies, including the weather example.

Rigid nominals, keys and the universal role need extra care. The general procedure first checks separate worlds for compatible witnesses. It can accept these witnesses when missing unnamed objects can safely be absent. Otherwise it [checks worlds together](protege/src/main/java/org/modalowl/SharedWorlds.java) over shared identities. For example, two distinct objects that both satisfy `necessarily owl:Thing` must fit in every world. The search can be expensive, particularly with many names and independent modal expressions. It has no fixed world limit.

The [two-successor example](examples/successors.omn) from the [Modal DL paper, Example 4](formal-results/papers/modal-dl/modal-dl-s5.pdf#page=8) requires two distinct successors in `A`. They can share the same possibilities without counting as one object.

```sh
./modalowl --dl consistent examples/successors.omn                                 # true
./modalowl --dl instance examples/successors.omn a 'r min 2 (necessarily possibly E)'  # true
./modalowl --dl instance examples/successors.omn a 'r min 2 E'                        # false
./modalowl --dl satisfiable examples/successors.omn C                                # false
```

[*Modal DL with S5 Possibility and Necessity*](formal-results/papers/modal-dl/modal-dl-s5.pdf) ([LaTeX](formal-results/papers/modal-dl/modal-dl-s5.tex)) gives tight combined complexity bounds.

| Role hierarchies | Consistency and actual satisfiability | Subsumption and instance entailment |
| --- | --- | --- |
| Regular SROIQ | N2ExpTime-complete | co-N2ExpTime-complete |
| Polynomial-time constructible role automata, including the chain-free case | NExpTime-complete | co-NExpTime-complete |

[Lean verifies the upper and lower bounds](formal-results/proof-map.md) for the object language, including the cost of computing the full named hierarchy. The results extend to unary datatypes under the capacity hypothesis in §7.1. Section 5 explains why [the wording of the OWL 2 ordering rule matters](https://arxiv.org/abs/2612.07506). The proofs start from a typed, decoded ontology with the stated regularity conditions. They cover the [role checks](formal-results/ModalDL/Validation/Profile.lean), [modal algorithms](formal-results/s5-dl.md) and a [single finite search for all five tasks](formal-results/ModalDL/Presence/Solver.lean). The Java implementation, document parsers and HermiT remain outside the proof.

## OWLAPI integration

Use [`ModalOWL`](protege/src/main/java/org/modalowl/ModalOWL.java) with the OWLAPI and HermiT versions from the selected Protégé installation. Select `ModalOWL.elReasonerFactory()` for Modal EL or `ModalOWL.dlReasonerFactory()` for Modal DL. The existing `ModalOWL.reasonerFactory()` entry point selects Modal DL.

```java
OWLOntologyManager manager = OWLManager.createOWLOntologyManager();
ModalOWL.install(manager);
OWLOntology ontology = manager.loadOntologyFromOntologyDocument(new File("examples/crew.omn"));
OWLReasoner reasoner = ModalOWL.dlReasonerFactory().createReasoner(ontology);
try {
    OWLClassExpression pilot = ModalOWL.parse(ontology, "Pilot");
    OWLClassExpression couldPilot = ModalOWL.possible(pilot);
    OWLAxiom law = manager.getOWLDataFactory().getOWLSubClassOfAxiom(
        couldPilot, ModalOWL.necessary(couldPilot));
    System.out.println(reasoner.isEntailed(law));  // true
} finally {
    reasoner.dispose();
}
```

Both [Modal EL](protege/src/main/java/org/modalowl/ElReasoner.java) and [Modal DL](protege/src/main/java/org/modalowl/ModalReasoner.java) support consistency, satisfiability, class hierarchies, instance and type queries, equality, subsumption and assertion checks. Both also provide the hierarchy of named object properties and the actual object and data property values of individuals. Modal DL additionally supports inverse expressions in property hierarchies, data property hierarchies and difference queries. It accepts all logical OWL 2 DL axiom types as entailment queries, including keys and datatype definitions. Data property value enumeration checks the literals in the ontology. An assertion query can test an additional literal. Buffered changes take effect on `flush()`. The editor hides the reserved OWLAPI property used to represent modal expressions internally.

## Verification

```sh
cargo test --locked
cargo clippy --locked --all-targets -- -D warnings
python3 protege/build.py --test
python3 protege/build.py --test-ui  # requires a graphical session
```

The [tests](protege/src/test/java/org/modalowl) check S5 laws, countermodels, qualified counts, rigid names, keys, datatypes, anonymous assertions, imports, edits, malformed input and round trips in all three formats. An [independent evaluator](protege/src/test/java/org/modalowl/ExhaustiveS5Test.java) enumerates all 15 nonempty sets of valuations of two Boolean observations. It checks 352 answers in the original fixtures and another 96 across all four possible clusters with two distinct named objects, no other objects and varying domains. For EL, [a separate evaluator](tests/presence.rs) compares consistency, satisfiability, instance and subclass answers across 64 combinations of laws, allowing aliases and disjoint domains.

The [EL tests](protege/src/test/java/org/modalowl/ElTest.java) distinguish S4 from S5 on the same input, check range inheritance and exercise edits outside the EL profile. The bundle tests discover both factories in Protégé's Felix framework, switch between them and classify with each one. The graphical test uses the standard axiom editors. See [formal verification](formal-results/README.md) for the Lean build, axiom audit and kernel replay.

The [Rust binary](src/main.rs) without arguments reads the [native EL protocol](src/protocol.rs) used by the plugin. With document arguments, `cargo run -- --el classify examples/weather.ttl` and `cargo run -- --dl consistent examples/crew.omn` use the same launcher as `./modalowl` after the build.
