# Checking the Modal DL paper in Lean

[Paper](papers/modal-dl/modal-dl-s5.pdf) · [LaTeX](papers/modal-dl/modal-dl-s5.tex) · [Overview of S5 reasoning](s5-dl.md) · [All imports](ModalDL.lean)

The main statements are in [Presence/Results.lean](ModalDL/Presence/Results.lean). They use the finite-stack machine definitions in [Transducer/Classes.lean](ModalDL/Transducer/Classes.lean). All declaration names on this page omit the leading `ModalDL.`.

## Table 1 and the decision procedure

| Scope | Main theorem | What must be supplied |
| --- | --- | --- |
| Object language, either level | `Presence.objects` | No hypothesis on datatypes or ordinary reasoning |
| Object language without proper chains | `Presence.chainless` | No automata input |
| Object language with a polynomial role-automaton construction | `Presence.polynomial_objects` | A [presentation](ModalDL/Short/Presentation.lean) including the hard fragment |
| Unary data, either level | `Presence.combined` | A single-exponential capacity test |
| Unary data with polynomial role automata | `Presence.polynomial_roles` | A presentation and the capacity test |
| Natural numbers with initial-segment ranges and singleton literals | `Presence.numeric` | The [capacity proof](ModalDL/Data/Capacity.lean) is included |

The [capacity criterion](ModalDL/Presence/Results.lean) is an equivalence. `Presence.capacity_iff` and `Presence.chainless_iff` characterize membership of consistency in NExpTime for explicit automata and for inputs without proper chains. `Presence.both_levels_iff` characterizes the full pair of tables. [`DataTest.reduction`](ModalDL/Data/Request.lean) proves the converse with a single name, one data property and no role laws.

[`Results.Table`](ModalDL/Results.lean) groups five completeness results. The positive decision problems are consistency and actual satisfiability. For instance and subclass entailment, the statement uses the **complement**, existence of a countermodel. Classification returns the full ordered Boolean matrix of named subsumptions. Its complexity is completeness for polynomial time with nonadaptive queries to the corresponding nondeterministic class, under polynomial-time metric reductions. `Results.Promised` gives the results on consistent premises, where the consistency question is trivial.

- `.single` means NExpTime. The basic representation includes correct explicit automata and counts their length. The [short-hierarchy results](ModalDL/Short/Bounds.lean) construct them from the input in polynomial time. The family condition includes the object documents whose normalized role-law list is empty.
- `.double` means N2ExpTime. The input contains the regular role hierarchy alone. The proof accounts for the exponential cost of constructing the automata.

[`Presence.verified_objects` and `Presence.verified`](ModalDL/Presence/Solver.lean) give one finite search for **all five tasks**. On a typed input the [validator](ModalDL/Validation/Profile.lean) decides exactly the regularity and simplicity conditions of §5. [`Presence.solve`](ModalDL/Presence/Solver.lean) returns `none` on a profile violation and `some false` or `some true` for an answer. `Presence.classify` checks the document once, collects the names and returns their matrix. Even an empty vocabulary produces a distinct result from rejection. The [role examples](ModalDL/Examples/Roles.lean) include an alternating cycle, permitted recursion at both ends of a rule, and counts under both modalities.

[`Solver.dispatch_correct`, `dispatch_decides` and `dispatch_objects`](ModalDL/Dispatch.lean) combine a [decidable fragment test](ModalDL/Direct/Decision.lean) with the direct translation and a general fallback. [`Solver.decide` and `Solver.objects`](ModalDL/Solver.lean) give a single ordinary search that works for all four decisions by each of the three strategies. [`Time.enumerated` and `Time.Decision.Member.search`](ModalDL/Time/Search.lean) prove that bounded deterministic certificate enumeration suffices. [`OWL.Algorithm`](ModalDL/OWL/Algorithm.lean) also handles classification over a supplied list of class names. [`OWL.AllClasses.full`](ModalDL/OWL/FullHierarchy.lean) computes the full hierarchy on a document alone. These are existence and correctness results for finite programs. Exhaustive enumeration would be expensive in practice.

## From semantics to ordinary reasoning

The [public semantics](ModalDL/Presence/Semantics.lean) uses nonempty local domains. Each name has a fixed identity and must exist at the evaluation world. The [translation](local-domains.md) separates an identity slot from membership in the domain. An object can satisfy a modal operand while absent. Inclusions and satisfiability use present witnesses. The joint reduction uses a slot for every identity in each world.

| Step for the public semantics | Lean entry points |
| --- | --- |
| Complement over the union of the domains | [`Presence.complement` and `local_extension`](ModalDL/Presence/Semantics.lean) · [`box_extension`, `diamond_extension`, `no_local_absence`, `Example.possible_nonexistence` and `Example.local_equivalence_not_modal`](ModalDL/Presence/Laws.lean) |
| S5 duality, collapse, rigid nominals and the disjoint-domain example | [`Presence.modal_nominal`](ModalDL/Presence/Semantics.lean) · [`dual`, `collapse`, `necessary_instance`, `nominal_inclusion` and `Example.actual_only`](ModalDL/Presence/Laws.lean) |
| Separating modal operands from local tests and restricting an auxiliary model | [`body_truth`, `guard_truth` and `restrict_model`](ModalDL/Presence/Compile.lean) |
| Extending a model, including role paths, counts and shared key targets | [`pad_model` and `compile_correct`](ModalDL/Presence/Padding.lean) · [`profile`](ModalDL/Presence/Profile.lean) |
| Direct translation with the private nonemptiness condition | [`Shortcut.direct`](ModalDL/Presence/Direct.lean) · [`Presence.dispatch`](ModalDL/Presence/Solver.lean) |
| Theorems 2 and 6. Bijections of adjacent address slices and reconstruction by permutations | [`Outer.Balanced.links`](ModalDL/Outer/Steps.lean) · [`Outer.realize` and `select`](ModalDL/Outer/Alignment.lean) |
| One exact shared-domain reduction, role profile and polynomial program | [`Outer.reduce_correct`](ModalDL/Outer/Translation.lean) · [`profile` and `Program.decide_eval`](ModalDL/Outer/Program.lean) · [`iff_answer` and `upper`](ModalDL/Outer/Questions.lean) |
| Separate-world filters followed by the exact check | [`general_correct` and `joint_correct`](ModalDL/Presence/Solver.lean) |
| Recovering occurrence semantics by guarding modal operands and making names persist | [`view_models` and `full_models`](ModalDL/Presence/Restriction.lean) · [`persist_correct`](ModalDL/Presence/Persistence.lean) |
| Polynomial translations on decoded binary input, with the same role automata | [`Program.document_eval` and `persistent_eval`](ModalDL/Presence/Encoding.lean) · [`Reduction.general` and `recover`](ModalDL/Presence/Reductions.lean) |
| Modal labels, deletion calls and query lengths measured before adding guards | [`Labels.unchanged` and `Presence.oracle`](ModalDL/Presence/Oracle.lean) |
| All ordered pairs of the original class names | [`Reduction.parallel` and `hierarchy_lower`](ModalDL/Presence/Hierarchy.lean) |

The two level parameters of `Presence.Bounds` describe the input and the time bound respectively. When supplied automata are unnecessary because they can be built in polynomial time, the input has the `.double` format and the time bound is `.single`.

### Auxiliary reductions

The following results use the auxiliary semantics in which only occurrences are available to the modalities. In the public solver the separate-world algorithms give rejection tests. The additional bijections above enforce the shared identity space required for unrestricted complement.

| Paper | Lean entry points |
| --- | --- |
| Sections 1 and 2. Worlds and class operators | [Frames, local domains, counts and `DL.Key.minimize`](ModalDL/Language.lean) · [`DL.S5.restrict_truth`, `dual`, `collapse` and `nominal`](ModalDL/S5.lean) · [`OWL.Access.ordinary` for all four decoded questions](ModalDL/OWL/Access.lean) |
| §2. Decoded syntax and all four queries | [Class expressions and unary data](ModalDL/OWL/Syntax.lean) · [Axioms](ModalDL/OWL/Axioms.lean) · [Normalization](ModalDL/OWL/Correct.lean) · [`OWL.Ask.correct` and `reduction`](ModalDL/OWL/Questions.lean) |
| Proposition 1. Direct translation on its restricted fragment | [Disjoint occurrences](ModalDL/Occurrences.lean) · [Permutations and `Direct.direct`](ModalDL/Permutations.lean) · [Same and different individuals](ModalDL/Direct/Rigid.lean) · [`Direct.Program.correct`](ModalDL/Direct/Compiler.lean) · [`Direct.Surface.Emit.correct`](ModalDL/Direct/Emit.lean) |
| Sections 3 and 9. Local classification | [`Direct.classify`](ModalDL/Direct/Separate.lean) · [`Shortcut.classify`](ModalDL/Shortcut.lean) |
| Separate support used in Theorem 2 | [`cluster_iff` and `search_correct`](ModalDL/Core.lean) · [`DL.compile_correct` and `finite_support`](ModalDL/Reduction.lean) · [Ordinary tests](ModalDL/Ordinary.lean) |
| Proposition 3. Deletion bound | [`Elimination.run_correct` and `run_bound`](ModalDL/Core.lean) · [`DL.Query.reduction`](ModalDL/QuerySize.lean) · [`OWL.Size.oracle`](ModalDL/OWL/Oracle.lean) |
| Example 4. Two successors with one vector | [`Examples.Successors.vectors`, `model` and `two_others`](ModalDL/Examples/Successors.lean) · [Query answers](ModalDL/Examples/Decisions.lean) |
| Proposition 5. On-demand search | [Find an uncovered vector](ModalDL/Demand/Probe.lean) · [Progress](ModalDL/Demand/Phase.lean) · [`Demand.solve_correct`, restarts and relaxation](ModalDL/Demand/Solve.lean) · [Prefix tests](ModalDL/Demand/Prefix.lean) · [Skipping extensions](ModalDL/Demand/Search.lean) · [`Demand.Terms.answer`](ModalDL/Demand/Correct.lean) · [Ordinary export](ModalDL/Demand/Export.lean) |
| §5. Checking the role conditions | [Unit and dependency paths](ModalDL/Validation/Graph.lean) · [Canonical rank](ModalDL/Validation/Rank.lean) · [Chain shapes](ModalDL/Validation/Shape.lean) · [Largest simple set](ModalDL/Validation/Simple.lean) · [`Validation.check_iff`](ModalDL/Validation/Profile.lean) |
| §5. Role assumptions and automata | [Rank and simplicity certificates](ModalDL/Regular.lean) · [Use sites](ModalDL/OWL/Profile.lean) · [Grammar](ModalDL/Regex/Grammar.lean) · [Exponential size](ModalDL/Regex/Size.lean) · [Short rules](ModalDL/Short/Machines.lean) |
| Ordinary theory underlying Theorem 6 | [Addresses](ModalDL/Address.lean) · [Keys](ModalDL/Key.lean) · [Recovering local models](ModalDL/Unpack.lean) · [`Target.reduce_correct`](ModalDL/Translation.lean) · [Polynomial size](ModalDL/PolynomialSize.lean) · [Profile](ModalDL/Profile.lean) · [Automata](ModalDL/Machines.lean) · [`OWL.reduce_cost`](ModalDL/OWL/Upper.lean) |
| Lemma 7. Simultaneous separation | [`Target.DataOK.test` and `Target.DataOK.separate`](ModalDL/Data.lean) · [`Target.Cut.keys`](ModalDL/Key.lean) |

The direct translation is proved for [decoded eligible inputs](ModalDL/Direct/Surface.lean) and for normalized tasks satisfying `Direct.Fragment`. The [one-world check](ModalDL/Direct/Point.lean) enforces the ordinary reading of the translated query. The general translation also handles nominals, keys and the universal object property. In §4.1, with $n$ rigid names and $m$ modal labels, the deletion method uses at most $2^{n^2+nm}(2^m+1)(2+nm+m2^m)$ ordinary tests. The time-complexity proof uses the separate polynomial translation of §6. It does not infer a nondeterministic time bound by multiplying the deletion bound by the cost of an oracle call.

## Upper bounds, lower bounds and classification

| Paper | Lean entry points |
| --- | --- |
| Proposition 8. Capacity and rows of data values | [Criterion](ModalDL/Presence/Results.lean) · [`DataTest.correct`](ModalDL/Data/Test.lean) · [`Certificate.Values.correct`](ModalDL/Certificate/Abridge.lean) · [Capacity certificates](ModalDL/Verifier/DataProof.lean) · [Directory independence for the object fragment](ModalDL/Data/Change.lean) |
| Lemma 9. Local structure | [Role closure](ModalDL/Certificate/Closure.lean) · [Paths](ModalDL/Certificate/Trace.lean) · [Selecting edges](ModalDL/Certificate/Select.lean) · [`Certificate.extract`](ModalDL/Certificate/SoundSelection.lean) · [`Certificate.Scene.truth`](ModalDL/Certificate/Interpret.lean) |
| Lemma 10. Connecting requests | [Local checks](ModalDL/Graph/Check.lean) · [Construction](ModalDL/Graph/Realize.lean) · [`Graph.System.Model.certificate` and `Accept.model`](ModalDL/Graph/System.lean) |
| Lemma 11. Sparse bounded tables | [`Graph.Conditions.compress`](ModalDL/Graph/Bound.lean) · [Support](ModalDL/Balance/Sparse.lean) · [Finite multiplicities](ModalDL/Balance/Small.lean) · [Infinite multiplicities](ModalDL/Balance/Ledger.lean) · [`Certificate.correct`](ModalDL/Certificate/Correct.lean) |
| Theorem 12. Checking certificates | [Verifier program](ModalDL/Verifier/Program.lean) · [`Verifier.upper`](ModalDL/Verifier/Upper.lean) · [Automaton expansion](ModalDL/Automaton/Storage.lean) · [`Regex.Emit.ordinary_upper`](ModalDL/Automaton/Ordinary.lean) |
| §8.1. Lower bounds from bounded runs | [Local tiling rules](ModalDL/Stack/Tiles.lean) · [`Stack.reduces`](ModalDL/Stack/Reduce.lean) · [Succinct chains](ModalDL/Grid/Chains.lean) · [`Grid.grid_iff`](ModalDL/Grid/Fill.lean) · [`Grid.reduction`](ModalDL/Grid/Program.lean) |
| §8.2. Machine costs | [Program semantics](ModalDL/Time/Program.lean) · [Compilation](ModalDL/Circuit/Program.lean) · [Nondeterministic simulation](ModalDL/Circuit/Time.lean) · [`Stack.within_iff`](ModalDL/Data/Objects.lean) · [`Transducer.equivalent`](ModalDL/Transducer/Equivalence.lean) |
| §8.2. Binary words | [`Stack.Binary.complete`](ModalDL/Stack/Binary.lean) takes arbitrary bits as input to the source machine and measures the reduction and decision times in bits. |
| Theorem 13. Changing the query and preserving consistency | [Independent components](ModalDL/BatchCorrect.lean) · [`OWL.lower` and `lower_consistent`](ModalDL/OWL/Lower.lean) · [`OWL.complexity`](ModalDL/OWL/Complexity.lean) |
| Corollary 14. Full hierarchy | [Quadratic batch](ModalDL/Time/Hierarchy.lean) · [Recovering answers](ModalDL/Time/Extract.lean) · [Collecting class names](ModalDL/OWL/Classes.lean) · [Metric reductions](ModalDL/OWL/FullHierarchy.lean) |

Both bounds use legal decoded encodings and count binary numerals. The lower bounds quantify over machine languages and include the machine-to-grid reduction. The upper bounds prove soundness for arbitrary guesses and completeness with bounded guesses. A bounded certificate may describe an infinite model.

The examples using permanent identity slots have separate proofs for [the S4/S5 distinction](ModalDL/Examples/Return.lean), [the failure of the direct translation on rigid nominals](ModalDL/Examples/Nominal.lean) and [two distinct successors with mutually supported possibilities](ModalDL/Examples/Successors.lean). [Branch selection and Boolean results](ModalDL/Examples/Decisions.lean) check the answers by applying the proved correct search specification.

## Reproduce and inspect

Run from `formal-results` with the [pinned Lean release](lean-toolchain).

```sh
lake build
lake env lean --trust=0 Audit.lean
lake env lean --run Replay.lean
```

[Audit.lean](Audit.lean) names the major results and prints their transitive axiom dependencies. [Replay.lean](Replay.lean) checks the module imports against the source files, rechecks all safe, total declarations in both developments from `Init` and `Std`, and audits their dependencies together. It rejects unexpected unsafe or partial declarations. The excluded helpers are generated by Lean's compiler. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. To inspect a statement in the Lean editor, open a file in this directory and use the following commands.

```lean
import ModalDL

#print ModalDL.Results.Table
#check ModalDL.Presence.objects
#check ModalDL.Presence.combined
#check ModalDL.Presence.capacity_iff
#check ModalDL.Validation.check_iff
#check ModalDL.Presence.verified_objects
#check ModalDL.Presence.oracle
#check ModalDL.Stack.Binary.complete
#print axioms ModalDL.Presence.objects
```

The input is a typed imports closure with decoded literal and range denotations. Parsing, import resolution, conformance of an external validator to OWL, the external undecidability result for a wider role condition, and the Java, Rust and HermiT implementations are outside these theorems. The capacity hypothesis for arbitrary unary data is explicit. The natural-number example does not establish it for every W3C datatype.
