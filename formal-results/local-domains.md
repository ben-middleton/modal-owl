# Rigid names and local domains

Both reasoners use the same convention for individual names. At the evaluation world $w_0$, every name in the imports closure or the question denotes an object. At another world the same object can be absent. Let $\Delta_w$ be the nonempty domain at $w$ and $a^*\in\Delta_{w_0}$ the fixed identity of $a$. Write $U$ for the universal object property. Then

$$
\{a\}^w=\{a^*\}\cap\Delta_w,\qquad
U^w=\Delta_w\times\Delta_w.
$$

| Condition | What it tests |
| --- | --- |
| $a=b$ | Equality of the two identities, even if neither is present locally |
| $x\in\{a\}^w$ | $x$ is present and is $a^*$ |
| $x\in(\exists U.\{a\})^w$ | Both $x$ and $a^*$ are present |
| $\{a\}\sqsubseteq C$ | $a^*$ belongs to $C$ wherever it occurs in the accessible worlds |
| $\top\sqsubseteq\exists U.\{a\}$ | $a^*$ occurs in every accessible world |

Different names may have the same identity. In that case they occur together. Two empty nominals at one world give no evidence of equality. For a present $x$, $\Diamond\{a\}$ is equivalent to $\{a\}$. A witness identifies $x$ with $a^*$, and reflexivity supplies the converse. In S5 the same holds for $\Box\{a\}$.

A single necessary inclusion $\{a\}\sqsubseteq\{b\}$ suffices to express identity. Its left side contains $a^*$ at the actual world, so $a^*=b^*$. Conversely, identities that coincide give the same nominal at every world, including worlds where both are absent. Both [EL](ModalEL/Presence.lean) and [DL](ModalDL/Presence/Laws.lean) prove this as `nominal_inclusion`.

A negative object assertion excludes precisely $(a^*,b^*)$ from the specified property at $w_0$. A negative data assertion excludes the specified object–value pair there. The rule requiring names at $w_0$ applies independently to the entire signature. Either sign of assertion can be local. A denial by itself allows the two names to coincide.

## A model with no common object

Take two worlds with domains $\{x\}$ and $\{y\}$, where $x\ne y$. Let the first be actual and put $a^*=x$. Give both worlds access to both. This is an S4 and an S5 model of an empty list of axioms with one name. At the actual world $\exists U.\{a\}$ holds of everything. It fails of $y$ at the other world. The [EL](ModalEL/PresenceExample.lean) and [DL](ModalDL/Presence/Laws.lean) proofs check these answers.

The [station example](../examples/presence.omn) goes further. It requires a witness for `possible WithoutLab` on `station`. The witness must contain the station and omit the lab. Both are present at the point, so the witness proves their identities differ. The law `{lab} SubClassOf Module` ensures that the lab is a module whenever present.

## Compiling local existence

The existing ordinary solvers assign every name a denotation. Give each world a larger carrier with a slot for every missing identity. A fresh unary predicate $E$ selects the public domain. Require $\top\sqsubseteq\exists U.E$ everywhere and assert $E(a)$ at the point for **every** name. The universal role in the auxiliary language ranges over the larger carrier. Translate a class $C$ to $g(C)$, false away from $E$. Write $h(C)=\neg(E\sqcap\neg g(C))$ for a condition that skips absent objects.

| Source | Auxiliary expression |
| --- | --- |
| $\top$, $\bot$ | $E$, $\bot$ |
| $A$, $\{a\}$ | $E\sqcap A$, $E\sqcap\{a\}$ |
| $C\sqcap D$, $C\sqcup D$ | $g(C)\sqcap g(D)$, $g(C)\sqcup g(D)$ |
| $\neg C$ | $E\sqcap\neg g(C)$ |
| $\exists r.C$, $\forall r.C$ | $E\sqcap\exists r.g(C)$, $E\sqcap\forall r.h(C)$ |
| $\bowtie k\,r.C$ | $E\sqcap(\bowtie k\,r.g(C))$ |
| $\Diamond C$, $\Box C$ | $E\sqcap\Diamond g(C)$, $E\sqcap\Box h(C)$ |

Use only constructors of the chosen language. Self and data restrictions add $E$ at the subject. A has-value restriction uses a singleton filler. Translate the class on each side of an inclusion, in a key, in a class assertion and in a query. Keep identity constraints and actual property assertions on their original arguments. Test failures of inclusion on **present** objects. In S4, a raw diamond label can travel back through a world where its object is absent. Conjoining $E$ only when reading the public class preserves this inference without creating an occurrence.

Object domains and ranges constrain edges between present endpoints. In DL, express them as guarded inclusions. Functionality becomes $E\sqsubseteq({\leq}1\,r.E)$, using the inverse for inverse functionality. The input already requires these roles to be simple. In EL, give each distinct range expression $C$ one marker $M_C$. Use the ordinary range $M_C$ and $E\sqcap M_C\sqsubseteq g(C)$. Reusing the marker keeps inherited ranges identical at a chain head and its last property.

## Why both directions work

From an auxiliary model keep the $E$ objects and restrict each relation to present arguments. Interpreting the names by their rigid identities gives the stipulated nominals. Induction gives the class translation in the table. Every remaining role path was an auxiliary path. Every matching key on present subjects and shared present targets was also an auxiliary match. This proves soundness even if the ordinary model has extra edges to absent slots.

Conversely, extend a public model with the missing identity slots. At each world choose a map $\pi$ onto its domain that fixes each present object. Map the other slots to a present named object if one exists, and otherwise to an arbitrary present object. Define the auxiliary relations by

$$
r'(x,y)\ \Longleftrightarrow\ r(\pi x,\pi y),\qquad
p'(x,v)\ \Longleftrightarrow\ p(\pi x,v).
$$

This also works for the universal and empty roles. A path projects to a path, so inclusions and chains survive. Reflexive edges are available on every slot. Extra copies cannot affect guarded counts. For a key with matching subjects, a present named object exists, so a common named target still projects to a present named target. In EL put every missing slot in every range marker and give present objects the intended range memberships. All point arguments are fixed. The resulting auxiliary model has the same answers.

The [common retraction](ModalEL/Retraction.lean) is used by both proofs. The [EL translation](ModalEL/Presence.lean) and [DL translation](ModalDL/Presence/Compile.lean) with its [converse](ModalDL/Presence/Padding.lean) give the semantic equivalences. The [Rust engine](../src/presence.rs) seeds a present point in each generated world. The [Java compiler](../protege/src/main/java/org/modalowl/Presence.java) can use a source class directly after adding $A\sqsubseteq E$. Both hide private symbols from the output. Neither implementation needs missing named slots when the signature has no names.

## Complexity and persistence

The translation adds only polynomially much syntax. It leaves the role hierarchy unchanged. The [EL bounds](ModalEL/PresenceBounds.lean) and [range checks](ModalEL/PresenceProfile.lean) compose with the [pointed query reduction](pointed-membership.md). For DL the [binary programs](ModalDL/Presence/Encoding.lean) and [reductions](ModalDL/Presence/Reductions.lean) transfer the [complexity tables](ModalDL/Presence/Results.lean) in both directions. The [hierarchy proof](ModalDL/Presence/Hierarchy.lean) collects source names before translation.

To recover the previous semantics add $\top\sqsubseteq\exists U.\{a\}$ for each name. Nonempty domains make this exactly the requirement that every named object persist. The [reverse DL reduction](ModalDL/Presence/Persistence.lean) uses these laws and preserves the promises on consistency, role automata and class vocabulary. Constant domains impose the additional requirement that **all** objects persist, including unnamed ones.
