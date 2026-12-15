# Lean verification of ModalOWL

Both Protégé reasoners require each rigid name to denote an object at the actual world. Other worlds may omit the object. In Modal DL, negation uses the union of the local domains, while a class assertion, satisfiability witness or inclusion test concerns a present object. The [semantics and proof of the translation](local-domains.md) explain how ordinary solvers can still use a slot for each identity at every world.

| Reasoner | Paper | Source | Main Lean module |
| --- | --- | --- | --- |
| Modal EL | [Subsumption for OWL 2 EL with S4 Possibility and the Role of Property Ranges](papers/modal-el/adding-a-possibility-operator-to-el.pdf) | [LaTeX](papers/modal-el/adding-a-possibility-operator-to-el.tex) | [ModalEL](ModalEL.lean) |
| Modal DL | [Modal DL with S5 Possibility and Necessity](papers/modal-dl/modal-dl-s5.pdf) | [LaTeX](papers/modal-dl/modal-dl-s5.tex) | [ModalDL](ModalDL.lean) |

## OWL 2 DL with S5 necessity and possibility

Start with the [proof map](proof-map.md) for the correspondence between sections of the [DL paper](papers/modal-dl/modal-dl-s5.pdf) and Lean declarations. [The S5 reduction](s5-dl.md) gives a shorter account of the semantics, the two translations and the searches used by the reasoner.

- [`Presence.objects`](ModalDL/Presence/Results.lean) proves the combined complexity bounds for consistency, actual satisfiability, instance entailment, subsumption and the full named class preorder. With regular role hierarchies the two existence problems are N2ExpTime-complete and the two entailment problems are co-N2ExpTime-complete. The hierarchy is complete for polynomial time with parallel N2ExpTime queries.
- [`Presence.chainless` and `Presence.polynomial_objects`](ModalDL/Presence/Results.lean) give the single-exponential bounds for hierarchies without proper chains and for families with a polynomial automata construction that include the hard fragment.
- [`Presence.combined` and `Presence.polynomial_roles`](ModalDL/Presence/Results.lean) give the results with unary data under the capacity hypothesis in §7.1. [`Presence.numeric`](ModalDL/Presence/Results.lean) discharges the hypothesis for a concrete infinite directory. [`Presence.capacity_iff` and `Presence.chainless_iff`](ModalDL/Presence/Results.lean) show that the hypothesis is also necessary for the single-exponential bound.
- [`Stack.Binary.complete`](ModalDL/Stack/Binary.lean) verifies hardness for machines reading arbitrary bit strings and measures the decision and reduction times in bits.
- [`Presence.verified_objects` and `Presence.verified`](ModalDL/Presence/Solver.lean) cover all five tasks with a common search. [`Validation.check_iff`](ModalDL/Validation/Profile.lean) proves that the [role checker](ModalDL/Examples/Roles.lean) accepts exactly the decoded documents and queries satisfying the paper's conditions. An invalid hierarchy is distinguishable from a negative answer and from an empty classification.
- [`Outer.reduce_correct`](ModalDL/Outer/Translation.lean) proves that the joint translation preserves the common identity space. [`Outer.upper`](ModalDL/Outer/Questions.lean) connects the translation to all four questions. Separate-world tests by deletion or on-demand search can reject impossible inputs early. [`Presence.oracle`](ModalDL/Presence/Oracle.lean) bounds the deletion calls and the length of the exact joint query.
- [`Presence.dispatch` and `Presence.decide_correct`](ModalDL/Presence/Solver.lean) verify a reference procedure that checks whether the direct counterpart translation applies and otherwise uses one of the general searches. [Worked examples](ModalDL/Examples/Decisions.lean) cover both paths.

The proofs start with a decoded, typed imports closure. They include syntax normalization, preservation of regularity and simplicity, ordinary decision bounds, machine reductions and the consistent-premise variants. The external specifications, parsing, validation of raw documents and code of the reasoners remain outside the proofs. The [EL result](#original-owl-2-el-and-s4-result) below has its own assumptions.

## Reproduce the verification

Run these commands in this directory with Lean 4.19.0 and Lake installed. All imports come from the project or the Lean distribution.

```sh
lake build
lake env lean --trust=0 Audit.lean
lake env lean --run Replay.lean
```

[Audit.lean](Audit.lean) reports transitive axiom dependencies for the listed results. [Replay.lean](Replay.lean) starts with `Init` and `Std` and resubmits every safe, total project declaration to Lean's kernel in dependency order. It also checks the transitive dependencies of the replayed declarations. Both checks allow only `propext`, `Classical.choice` and `Quot.sound`.

The [worked example](../examples/successors.omn) and [comparison between S4 and S5](../examples/actual.omn) run with the [document CLI](../README.md#try-it).

## Building the papers

The [Modal EL](papers/modal-el/) and [Modal DL](papers/modal-dl/) directories each contain the LaTeX source and the published PDF. With TeX Live and `latexmk` installed, run either command from `formal-results/`. The `-cd` option puts the output beside the source.

```sh
latexmk -cd -pdf -halt-on-error papers/modal-el/adding-a-possibility-operator-to-el.tex
latexmk -cd -pdf -halt-on-error papers/modal-dl/modal-dl-s5.tex
```

To remove the intermediate files while keeping both PDFs, run the following commands from the same directory.

```sh
latexmk -cd -c papers/modal-el/adding-a-possibility-operator-to-el.tex
latexmk -cd -c papers/modal-dl/modal-dl-s5.tex
```

## Original OWL 2 EL and S4 result

This project verifies the reduction in section 4 of [*Subsumption for OWL 2 EL with S4 Possibility and the Role of Property Ranges*](papers/modal-el/adding-a-possibility-operator-to-el.pdf#page=9). The starting point is a single OWL axiom list. Class assertions and positive and negative object and data property assertions hold at the evaluation world. Subclass axioms and keys hold throughout its accessible worlds. Given a correct ordinary consistency procedure, [`ModalEL.varying_profile_ordinary`](ModalEL.lean) proves that the answer has the specified meaning at every point satisfying the ontology. It bounds the number and size of the ordinary queries by polynomials. The semantics allows nested possibility, singleton nominals, varying nonempty object domains and different names for the same object.

**Where polynomial time applies.** The paper proves P-completeness when the chain-range check accounts for equivalent object properties. First treat each equivalence as mutual subproperty inclusions. Then check that every range inherited by the head of a property chain is also inherited by its last role. Section 4.7 proves the cost of the ordinary consistency step on these inputs. The modal reduction and its query bounds hold independently of that condition.

**Classification.** Under the expanded check, computing the full matrix of necessary inclusions between requested class names is FP-complete under logspace metric reductions. [Appendix B](papers/modal-el/adding-a-possibility-operator-to-el.pdf#page=26) shows how one row of one classification can encode every output bit of a polynomial-time computation.

[`ModalEL.FP.Full.hard`](ModalEL/FP/Results.lean) proves the lower bound from arbitrary polynomial-time machines on binary inputs. It applies even to consistent ontologies containing only conjunctions of names on the left of inclusions and one name on the right. [`Full.positive_complete`](ModalEL/FP/Results.lean) proves both bounds for this fragment without an oracle. For any profile containing this fragment, [`Full.complete_iff`](ModalEL/FP/Results.lean) proves that classification is FP-complete exactly when atomic subsumption is in P. The paper proves the single-pair bound under the expanded range check. [`Full.from_checker`](ModalEL/FP/Results.lean) connects the result to the verified modal reduction given a polynomial-time implementation of the checker and correct answers to its ordinary queries.

**Why the distinction matters.** The literal test in [OWL 2 EL §2.2.6](https://www.w3.org/TR/owl2-profiles/#Global_Restrictions) follows explicit subproperty axioms. A range on an equivalent property can escape that test. Proposition 1 shows how this admits an EXPTIME-hard fragment even without possibility. [`RangeExample.lean`](ModalEL/RangeExample.lean) verifies the local encoding of a universal restriction and its different outcomes under the two checks. The hardness argument uses the [Horn-ALC reduction in §6.2](https://iccl.inf.tu-dresden.de/w/images/c/cb/TOCL-2011-0035.pdf#page=32).

**Constant object domains.** [Appendix A](papers/modal-el/adding-a-possibility-operator-to-el.pdf#page=24) proves that atomic subsumption becomes NP-hard even for consistent sets of class inclusions. The first reduction uses the universal object property and no individual names. The second uses one nominal and one ordinary property without the universal property. A satisfying assignment supplies one object that witnesses all the clauses. Under varying domains that object can be absent from earlier worlds.

[`ModalEL.ConstantDomain.np_hard`](ModalEL/ConstantHardness.lean) gives polynomial-time many-one reductions from every language in NP to both fragments. The proof reuses the [machine model](ModalDL/Stack/Machine.lean) and [compiler for binary inputs](ModalDL/Stack/Binary.lean) from Modal DL. It turns a polynomially bounded accepting computation into a CNF satisfiability question and then into a fixed atomic subsumption query. Lean checks the construction time in bits and proves that every output has a model with the queried subclass inhabited.

**Actual and necessary instances.** The [query translation and examples](pointed-membership.md) cover consistency, satisfiability at the point, checking both kinds of membership and computing the necessary class hierarchy. A necessary assertion uses the singleton inclusion `{a} SubClassOf C`. Use a has-value restriction for `C` to require an edge wherever its subject exists. This implies that any named object of the edge is present there too.

The S4 laws `C ⊑ ◇C`, `◇◇C = ◇C` and the rigid-nominal identity `◇{a} = {a}` are [proved for local occurrences](ModalEL/Presence.lean).

## What the theorem assumes

- The input is the finite axiom closure in OWL abstract syntax. Supply a canonical ordering for unordered OWL operands, resolved identifiers, and decoded literals with one index per distinct value. The [split into actual assertions and necessary laws](ModalEL/PointedOWL.lean) precedes normalization. The logical normalization of property assertions, equivalences, disjointness, domains, and has-value restrictions is checked. The separate datatype compiler takes definitions in dependency order and limits each range to at most 19 primitive leaves plus one per distinct decoded literal value. The main theorem takes the resulting ranges as input. Document parsing, import resolution, lexical decoding, and validation of the input's OWL global restrictions are external. [Surface syntax and normalization](ModalEL/Normalization.lean) · [Datatype definitions](ModalEL/Datatypes.lean) · [OWL 2 EL profile](https://www.w3.org/TR/owl2-profiles/#OWL_2_EL)
- Worlds share a data domain. `DataMap` records the exact type of each value and supplies fresh values of every exact type outside the finite literal vocabulary. The formalization proves the common-type law, constructs an explicit symbolic map, and proves ordinary consistency is invariant across admissible maps that agree on the decoded literals. Identifying these types with the W3C numeric, string, time, binary, IRI, and XML value spaces uses the standard datatype interpretations. [Datatype model](ModalEL/Logic.lean) · [Invariance proof](ModalEL/DataTransport.lean) · [OWL 2 datatype maps](https://www.w3.org/TR/owl2-syntax/#Datatype_Maps)
- `CorrectOnQueries` requires agreement with ordinary satisfiability for every fact list within the length bound, including lists the algorithm may never visit. The auxiliary all-worlds algorithm [`full_profile`](ModalEL.lean) uses separate class and proxy indices. [`full_profile_ordinary`](ModalEL.lean) exports the proxies to fresh class names while preserving consistency and query size. The paper supplies the ordinary decision procedure, the reduction from monotone circuit value, and the separate nominal-free argument in Section 3. Lean checks the modal algorithm, the one-world embedding and the reduction to atomic queries. A concrete reasoner's correctness and machine running time are outside this proof. [Ordinary query export](ModalEL/Ordinary.lean) · [Oracle interface](ModalEL/Verification.lean) · [Atomic queries](ModalEL/LowerBound.lean)

## Following the proof

| Statement | Lean declaration |
| --- | --- |
| The public tests distinguish existence at the point from membership wherever present | [`Entails`, `consistency_test`, `satisfiable_test`, `instance_test`, `necessary_instance`](ModalEL/Presence.lean) |
| Restriction and padding preserve the answers, including keys and ranges | [`compile_correct`](ModalEL/Presence.lean) · [`compile_size` and `translation_bound`](ModalEL/PresenceBounds.lean) |
| Local domain guards preserve the self and range checks | [`profile`](ModalEL/PresenceProfile.lean) |
| The split preserves entailment, using a fresh class to guard negative assertions | [`split_correct`, `owl_entails_iff`](ModalEL/PointedOWL.lean) |
| Property queries test actual membership or the impossibility of an edge at the point | [`object_test`, `data_test`, `negative_object_test`, `negative_data_test`](ModalEL/Presence.lean) |
| A point test or necessary inclusion reduces to one all-worlds inclusion | [`reduction`](ModalEL/Pointed.lean) and [`translation_correct`](ModalEL/PointedOWL.lean) |
| Necessary surface laws and their normal forms agree at every world | [`normalize_correct`](ModalEL/Normalization.lean) |
| Replacing nested diamonds by proxies preserves countermodels in both directions | [`Source.counter_equiv`](ModalEL/Source.lean) |
| Ordinary consistency implements the pointed tests | [`ordinary_spec`](ModalEL/Queries.lean) |
| Saturation rules preserve every modal countermodel | [`invariant_add`](ModalEL/Tests.lean) |
| One local model realizes precisely the entailed observations in a finite list | [`simultaneous`](ModalEL/Materialization.lean) |
| A consistent closed table unfolds into a varying-domain S4 countermodel | [`counter_of_closed`](ModalEL/Completeness.lean) and [`Diagram.proxy_exact`](ModalEL/Tree.lean) |
| Generated inclusions preserve the permitted self roles | [`profile_preservation`](ModalEL/Profile.lean) |
| Both forms of the range check survive query construction and export | [`range_condition_preserved`, `expanded_range_preserved`, `export_literal_range`, `export_expanded_range`](ModalEL/RangeCondition.lean) |
| The classifier enumerates exactly the necessary atomic inclusions over a finite signature | [`Presence.hierarchy_correct` and `hierarchy_polynomial`](ModalEL/PresenceHierarchy.lean) |
| Polynomial-time computability transfers between one entry and the full matrix | [`Batch.hierarchy_entry`, `Presentation.upper_from_pairs`, `Presentation.pair_of_upper`](ModalEL/FP/Hierarchy.lean) |
| A deterministic computation determines exactly the entailed output entries | [`Simulation.entry`](ModalEL/FP/Rules.lean) · [`Simulation.extract`](ModalEL/FP/Trace.lean) |
| The reduction writes the OWL input and decodes one answer in logarithmic workspace | [`Log.Stream.logspace`](ModalEL/FP/Space.lean) · [`Full.preprocessing` and `Full.input_size`](ModalEL/FP/Profile.lean) · [`Emit.postprocessing`](ModalEL/FP/Postprocess.lean) |
| Classification is FP-complete for the conjunction fragment and inherits the full profile's single-pair upper bound | [`Horn.solve_eval`](ModalEL/FP/Solver.lean) · [`Full.positive_pairs`](ModalEL/FP/Positive.lean) · [`Full.hard`, `Full.complete_iff`, `Full.positive_complete`](ModalEL/FP/Results.lean) |
| Both constant-domain queries are entailed exactly for satisfiable CNFs, and their premises always have a model | [`constant_iff_sat`, `consistent`, `varying_counter`](ModalEL/ConstantDomain.lean) |
| Both encodings stay within their stated fragments and have linear structural size | [`allowed_syntax`, `range_checks`, `linear_size`, `reductions`](ModalEL/ConstantBounds.lean) |
| The CNF formulas describe precisely the accepting computations of the given length | [`Tableau.computation`](ModalEL/TableauCNF.lean) · [`Tableau.Print.program_eval`](ModalEL/TableauProgram.lean) |
| Each CNF translates to the specified OWL input in polynomial time and the full composition proves NP-hardness | [`polynomial_reduction`](ModalEL/ConstantTime.lean) · [`cnf_reduction`, `owl_reduction`, `np_hard`](ModalEL/ConstantHardness.lean) |

The local-model proof selects finitely many data witnesses per subject. All named subjects in one factor share a witness pool, so a common encoded key value decodes consistently at both subjects. This proves the simultaneous-observation lemma even for object and data keys and functional data properties. The auxiliary tree carries the chosen object and all rigid identity slots across an edge. Restriction discards absent slots at each world. Only present objects can witness public class membership. [Product construction](ModalEL/Product.lean) · [Tree construction](ModalEL/Tree.lean) · [OWL key semantics](https://www.w3.org/TR/owl2-direct-semantics/#Keys)

For one translated query, let `m` count modal occurrences in the normalized laws, actual facts and query, adding two when the query is necessary and there is at least one actual assertion after adding the implicit presence facts. Let `n` be the number of rigid names. Equal fillers use their first slot in [the table](ModalEL/Source.lean). The algorithm has `T = 1 + m(1+n)` possible local tests and `F = 1 + T + n² + m(1+n)(m+n+mn)` possible facts. It makes at most `F²T` ordinary consistency calls. On a vocabulary of `k` class names, the verified hierarchy bound is `k²F²T`. The formal size bound also covers expansion of n-ary axioms and the full syntax tree of every generated query. [Finite counts](ModalEL/Finite.lean) · [Saturation](ModalEL/Algorithm.lean) · [Surface size bound](ModalEL/SurfaceBounds.lean)

The [native reasoner](../src/modal.rs) implements the direct variant in section 4.5 of the paper. With actual premises, a necessary inclusion gets a separate test for a reachable counterexample. The Lean bound above applies to the translated queries. The [native tests](../tests/pointed.rs) compare the two methods.

## Checked examples

The [public EL example](ModalEL/PresenceExample.lean) and [public DL example](ModalDL/Presence/Laws.lean) verify a two-world countermodel with disjoint singleton domains and a rigid name. The remaining examples use the auxiliary semantics with permanent named slots.

The [point examples](ModalEL/PointedExamples.lean) verify the different answers for actual and necessary membership in [the Child and Adult ontology](../examples/actual.ttl). They also exhibit an object that exists only in another possible world. The key example starts with an actual possibility assertion and derives equality of two rigid individuals when singleton inclusions guarantee a common data value that triggers a key at an accessible world. The domain example exhibits a two-world countermodel with two objects in the evaluation world and one in another accessible possible world. A separate theorem proves the same inclusion under the constant-domain assumption. [Examples](ModalEL/Examples.lean)
