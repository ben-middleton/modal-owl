# Deciding OWL 2 DL with S5 class operators

Modal DL extends [OWL 2 DL](https://www.w3.org/TR/owl2-syntax/#Global_Restrictions_on_Axioms_in_OWL_2_DL) with two unary class expressions, $\Diamond C$ and $\Box C$. The [compiler](../protege/src/main/java/org/modalowl/Compiler.java) and [reasoner](../protege/src/main/java/org/modalowl/S5.java) use the following reduction. The [Lean proofs](proof-map.md) cover the modal semantics, algorithms and combined complexity results in the [companion paper](papers/modal-dl/modal-dl-s5.pdf) ([LaTeX](papers/modal-dl/modal-dl-s5.tex)). [Modal EL](papers/modal-el/adding-a-possibility-operator-to-el.pdf) uses a separate S4 procedure.

## Semantics and questions

Accessibility is an equivalence relation. Keep just the equivalence class of the evaluation world $w_0$. All its worlds see exactly these worlds, so this restriction preserves the truth of every subexpression. Write $W$ for this nonempty cluster. Each $w\in W$ has a nonempty domain $\Delta_w$. The domains may overlap arbitrarily. Every individual name in the closure or query denotes an object at $w_0$. Its identity is fixed, but it may be absent elsewhere. Thus $\{a\}^w=\{a^*\}\cap\Delta_w$. Different names can coincide.

Use the [OWL 2 Direct Semantics](https://www.w3.org/TR/owl2-direct-semantics/) in each world. Classes and properties may vary. The universal object property is $\Delta_w^2$. Data values and the datatype map are shared. For $x\in\Delta_w$ put

$$
\begin{aligned}
x\in(\Diamond C)^w &\iff \exists v\in W\quad x\in\Delta_v \text{ and } x\in C^v,\\
x\in(\Box C)^w &\iff \forall v\in W\quad x\in\Delta_v \implies x\in C^v.
\end{aligned}
$$

Consequently $\Box C=\neg\Diamond\neg C$. A modal formula has the same truth value at every occurrence of an object. In particular $\Box\Diamond C=\Diamond C$ and $\Diamond\Box C=\Box C$. The guard on necessity applies to named and unnamed objects alike.

All imported and local class assertions and positive and negative property assertions hold together at $w_0$. Anonymous individuals in assertions are existentially bound at that point, with independent blank-node scopes per document. All other logical axioms, including keys, hold at every world. A negative assertion excludes only the specified pair at the point. Each key compares present named subjects and shared present named object values within one world. Identity of two names, however established, applies throughout $W$.

A consistency test asks for a point satisfying the assertions. Satisfiability additionally requires an instance of the queried expression at that point. To refute $C(a)$, require $\neg C(a)$ at the point. To refute $X\sqsubseteq Y$, require some world with an instance of $X\sqcap\neg Y$. That world and object need not belong to the actual test. This is why an assertion $C(a)$ and the inclusion $\{a\}\sqsubseteq C$ can have different consequences.

## The direct counterpart translation

Consider laws and a class query without nominals, keys or the universal object property. Individual names may still occur in the actual assertions, provided that no modal operand there mentions a name. Same and different individual assertions just constrain the fixed assignment of names.

Replace $\Diamond C$ by $\exists R.C'$ and $\Box C$ by $\forall R.C'$ recursively. Give the fresh counterpart role $R$ reflexivity, symmetry and transitivity. The role is separate from every input property hierarchy and occurs only in existential and universal restrictions, so its non-simplicity is harmless.

**From worlds to an ordinary interpretation.** Form the disjoint union of local occurrences $(w,x)$. Two occurrences are $R$-related exactly when they represent the same object. Keep ordinary object edges within their summands. This preserves inverse edges, loops, counts, property chains and the other local laws. Data edges retain their values. Interpret names by their actual occurrences. The translation of each modal operator is exact by construction. Nominals outside modalities in actual assertions are evaluated in the actual summand.

**From an ordinary interpretation to worlds.** Let the worlds be all permutations $f$ of its object domain that move each $x$ only within its $R$-class. Take the identity as the point and keep the names fixed. Pull classes and ordinary properties back along $f$. For instance, $r^f(x,y)$ holds exactly when $r(f(x),f(y))$ holds in the ordinary interpretation. A bijection preserves distinct successors, identity, and all local restrictions. For any $y$ related to $f(x)$, swapping $x$ and $y$ produces a permitted permutation $g$ with $g(x)=y$. Conversely all $g(x)$ are related to $f(x)$. This proves both modal clauses by induction. The [permutation proof](ModalDL/Permutations.lean) establishes the full equivalence. [`Direct.Surface.Emit.correct`](ModalDL/Direct/Emit.lean) also verifies the cost and output profile for this fragment.

For a necessary class query one can classify the translated laws alone after checking actual consistency. A counterexample in a separate model of those laws can be joined to a satisfying point by disjoint union, interpreting names in the point's component. The query has no names and the local laws are preserved. With no modal expressions and at most one rigid name, ordinary classification of the auxiliary laws also suffices. In this case no choice of equality between distinct names can couple the two tests. With more names the implicit presence assertions can force an equality even without explicit facts. Lean verifies the [disjoint union](ModalDL/Direct/Separate.lean), the [direct translation with local domains](ModalDL/Presence/Direct.lean) and the [auxiliary case with no modal labels](ModalDL/Shortcut.lean).

## Why the general case needs more

In a plain counterpart interpretation, two distinct elements $x R a$ would give $x\in\Diamond\{a\}$ but $x\notin\{a\}$. Our rigid semantics entails $\Diamond\{a\}=\{a\}$. A universal role over the disjoint union would also reach other worlds' objects. Making $R$ symmetric alone fixes neither problem. We instead record just the observations that must agree across worlds and ask separate ordinary DL questions.

## A finite test for the full language

First [compile local existence](local-domains.md). Below, the tests operate on the resulting auxiliary domains, which contain permanent slots for all names. Public classes and query operands are restricted to the private class $E$ of present objects. Every named slot must belong to $E$ at the point. Elsewhere even a slot carrying a true diamond label can be absent. Its positive bit requires a present witness in some world. Membership in $E$ stays local and is never part of the shared vector.

Translate boxes by duality. For each distinct translated diamond operand $F_i$ use a fresh atomic label $P_i$. Replace the diamond by its label, starting at the innermost expressions, and include $F_i\sqsubseteq P_i$ among the local laws. This accounts for reflexivity. Nested operands may themselves contain labels. An occurrence of an object has a vector of $m$ bits giving its memberships in the $P_i$. In a genuine model the vector is constant across all occurrences of that object.

Let $N$ be the $n$ individual names of the finite input and query. A candidate consists of three finite choices.

1. Choose the equality relation on $N$.
2. Choose one vector for each name.
3. Choose a set $S$ of vectors permitted for objects distinct from every name.

Each local test enforces the translated laws and these choices. Require the chosen equalities and inequalities, assert the positive and negative labels of each name, and use the inclusion

$$
\top\sqsubseteq \{a_1,\ldots,a_n\}\ \sqcup\ \bigsqcup_{t\in S} T_t,
\qquad
T_t=\bigsqcap_{i:t_i=1}P_i\ \sqcap\ \bigsqcap_{i:t_i=0}\neg P_i.
$$

An empty enumeration or disjunction here means bottom, and an empty conjunction means top. These are ordinary OWL 2 DL expressions. The reasoner uses anonymous witnesses for nonemptiness tests so it does not enlarge the set of rigid names or introduce named participants in keys.

Accept a candidate when every required test below admits a local interpretation. Different rows and different instances of one row may use different interpretations.

| Test | Extra local requirement |
| --- | --- |
| Point | All actual facts, including any actual query condition |
| Counterexample | The requested failure of a necessary inclusion, when applicable |
| Named witness | For each $a$ and positive bit $i$ of its vector, require $F_i(a)$ |
| Unnamed witness | For each $t\in S$ and $i$ with $t_i=1$, require an unnamed instance of $T_t\sqcap F_i$ |

There are $2^{n^2+nm+2^m}$ Boolean candidates, counting invalid equality tables. At most $Q=2+nm+m2^m$ ordinary tests suffice for each. This establishes decidability relative to ordinary consistency. A successful local interpretation can be infinite.

### Proof of the test

**Necessity.** Read the equalities, named vectors and all realized unnamed vectors from a cluster. Each positive bit has a witness by the diamond clause. The witness for an unnamed object is still unnamed by rigidity. Every listed test is realized by one of the original worlds.

**Sufficiency.** Use the successful local interpretations as templates. Interpret each name by its fixed equality class. An unnamed object in a template gets an ID consisting of its vector and a distinct address. Use a common address pool containing every pair of a template and one of its local objects. Make copies of the templates with all permutations of addresses. Each copy still embeds its domain injectively, so it respects qualified counts, self edges, inverse roles, nominals and keys. All copies are mutually accessible. Use a copy of the point template as the evaluation world.

If a named object's bit is true, its named witness template realizes the operand. For an unnamed object with vector $t$ and address $k$, take the corresponding witness of type $t$ and swap its address with $k$ in a copy of that template. The copy realizes the operand for the required object. Conversely, whenever the operand holds in a copy, the local inclusion forces the bit there. The ID preserves the entire vector in every other copy containing the object. This proves exactness of the labels. Induction over the original expressions now recovers the intended interpretation of both operators.

All these tests use the same OWL datatype map and decoded literal values. Ordinary properties are local. No unnamed data witness needs to be identified between different worlds, and changing the object addresses never changes the data values. The OWL 2 DL restriction on the top data property permits unused values in the shared data domain.

## Eliminating unsupported vectors

For each equality table and assignment of named vectors, start with $S$ containing all $2^m$ vectors. If every active test succeeds, accept. If a point, counterexample or named test fails, abandon this assignment. If an unnamed test for $t$ fails, delete $t$ and restart the tests. Shrinking $S$ strengthens the local constraints, so the failed test cannot become satisfiable. Only deleting $t$ can remove its obligation. This argument preserves mutual support between vectors, as in [the two-successor example](../examples/successors.omn).

There are at most $2^m$ deletions and one final scan per assignment. The deterministic reference procedure therefore takes at most

$$
2^{n^2+nm}(2^m+1)(2+nm+m2^m)
$$

local calls. Each query has length at most a polynomial in the original input length times $1+2^m$. [`Elimination.run_correct` and `Elimination.run_bound`](ModalDL/Core.lean) prove correctness and the call count. [`Presence.Labels.unchanged` and `Presence.oracle`](ModalDL/Presence/Oracle.lean) show that the guards preserve the number of modal occurrences and that $n+m$ is bounded by the original decoded input length.

## Combined complexity

The [paper, §6](papers/modal-dl/modal-dl-s5.pdf#page=10), gives a separate polynomial translation into one ordinary theory. It uses addresses to distinguish local domains, a centre in each domain to locate its names and witness edges that preserve the object's modal vector. This avoids listing exponentially many permitted vectors in the output. A bounded table records local tests, multiplicities and edge requests. The [ordinary certificate theorem](ModalDL/Certificate/Correct.lean) and [verifier](ModalDL/Verifier/Upper.lean) give the upper bounds, even for inputs with only infinite models. [Reductions from bounded machine runs](ModalDL/Stack/Reduce.lean) give matching lower bounds.

| Problem | Regular SROIQ hierarchies | Polynomial-time constructible role automata |
| --- | --- | --- |
| Consistency and actual satisfiability | N2ExpTime-complete | NExpTime-complete |
| Subsumption and instance entailment | co-N2ExpTime-complete | co-NExpTime-complete |
| Computing the explicit named class preorder | $\mathsf{FP}^{\mathsf{N2ExpTime}}_{\parallel}$-complete | $\mathsf{FP}^{\mathsf{NExpTime}}_{\parallel}$-complete |

The last row allows polynomially many nonadaptive oracle questions and uses polynomial-time metric reductions. The decision bounds use polynomial many-one reductions. [`Presence.objects` and `Presence.chainless`](ModalDL/Presence/Results.lean) require no datatype hypothesis. The polynomial-automata lower bounds assume that the family includes the object inputs with no role laws after normalization. With unary data, [`Presence.combined`](ModalDL/Presence/Results.lean) assumes that the existence of at least $k$ distinct values satisfying a conjunction of signed range tests has a nondeterministic exponential-time test, counting the directory and binary threshold. The [capacity criterion](ModalDL/Presence/Results.lean) proves that the hypothesis is necessary for the single-exponential bound even with no role laws. [`Numeric.directory_member`](ModalDL/Data/Capacity.lean) proves the hypothesis for natural numbers with initial-segment ranges and singleton literals.

Section 5 requires a regular role hierarchy. [Hoehndorf, §8.4](https://arxiv.org/abs/2612.07506) shows why a literal reading of the [OWL 2 property ordering rule](https://www.w3.org/TR/owl2-syntax/#Global_Restrictions_on_Axioms_in_OWL_2_DL) can allow undecidable cases. The [profile tests](../protege/src/test/java/org/modalowl/IntegrationTest.java) exercise a nonregular example and permitted recursion in both directions.

## Additional entailment queries

A property chain inclusion fails if there is a path whose endpoints lack the proposed superproperty edge. Mark its endpoint with a fresh class $X$ and require a path to $X$ together with the absence of any superproperty edge to $X$. Conversely, a counterexample can interpret $X$ as the singleton endpoint in that world. An empty path tests reflexivity. For disjoint properties, a fresh subproperty of both can single out a shared edge. For a datatype definition, a fresh data property can select any value in the symmetric difference of the two ranges.

To refute a [key](https://www.w3.org/TR/owl2-direct-semantics/#Keys), the counterexample world needs two distinct members of its class sharing one value per key property. Both subjects and all shared object values must belong to the local OWL set `NAMED`. This set includes the locally present denotations of the rigid names and can include more elements. The reasoner uses temporary individual names **only in this local test** for these participants and a shared existential data value for each data property. In a model with a key violation the participants supply these witnesses. In the other direction the temporary names can be forgotten while retaining the local `NAMED` set, which still witnesses the violation. The temporary names impose no additional existence requirements at the point or in the other witness worlds.

## Implementation and proof boundary

The Java search tries negative decisions in batches. A failed prefix excludes all extensions. A preliminary relaxation lets named objects take witnesses with the right vector but a different identity. Failure already excludes every rigid assignment. A successful relaxation still requires the rigid checks.

For a fixed assignment, the implementation builds a set of supported vectors on demand. Objects realizing every positive operand locally can use their current world. If a required world cannot be built using those objects, the names and the vectors already selected, try again with all vectors except those proved impossible. A satisfying world must then contain an uncovered object. The reasoner chooses its bits by ordinary consistency tests and requests its witnesses. A vector whose witness fails even in the unrestricted test is impossible in every solution of the current assignment. Exclude it for unnamed objects and reconsider the earlier obligations. Between exclusions the selected set only grows. Both sets are finite. Mutual support is permitted, including cycles.

[`Demand.Terms.answer`](ModalDL/Demand/Correct.lean) verifies the abstract on-demand procedure using a correct local test. [`Solver.answer_correct`](ModalDL/Solver.lean) implements that interface with a finite certificate search and proves the result for each of the four questions. [`Presence.dispatch`](ModalDL/Presence/Solver.lean) verifies the choice of direct or general translation. [`Validation.check_iff`](ModalDL/Validation/Profile.lean) verifies the regularity and simplicity checks, including the query's operands. [`Presence.verified_objects` and `Presence.verified`](ModalDL/Presence/Solver.lean) combine these steps for the individual questions and the full class hierarchy. The [proof map](proof-map.md) lists the precise statements and assumptions. The implementation's document handling, HermiT calls, additional entailment queries above and runtime behaviour are outside the verification.
