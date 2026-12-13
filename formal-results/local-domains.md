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

Different names may have the same identity. In that case they occur together. Two empty nominals at one world give no evidence of equality. For a present $x$, $\Diamond\{a\}$ is equivalent to $\{a\}$. A witness identifies $x$ with $a^*$, and reflexivity supplies the converse. In Modal DL, $\Box\{a\}$ also requires persistence. On present objects it is equivalent to $\{a\}\sqcap\Box\top$.

A single necessary inclusion $\{a\}\sqsubseteq\{b\}$ suffices to express identity. Its left side contains $a^*$ at the actual world, so $a^*=b^*$. Conversely, identities that coincide give the same nominal at every world, including worlds where both are absent. Both [EL](ModalEL/Presence.lean) and [DL](ModalDL/Presence/Laws.lean) prove this as `nominal_inclusion`.

A negative object assertion excludes precisely $(a^*,b^*)$ from the specified property at $w_0$. A negative data assertion excludes the specified object–value pair there. The rule requiring names at $w_0$ applies independently to the entire signature. Either sign of assertion can be local. A denial by itself allows the two names to coincide.

## A model with no common object

Take two worlds with domains $\{x\}$ and $\{y\}$, where $x\ne y$. Let the first be actual and put $a^*=x$. Give both worlds access to both. This is an S4 and an S5 model of an empty list of axioms with one name. At the actual world $\exists U.\{a\}$ holds of everything. It fails of $y$ at the other world. The [EL](ModalEL/PresenceExample.lean) and [DL](ModalDL/Presence/Laws.lean) proofs check these answers.

The [station example](../examples/presence.omn) goes further. It requires a witness for `possibly WithoutLab` on `station`. The witness must contain the station and omit the lab. Both are present at the point, so the witness proves their identities differ. The law `{lab} SubClassOf Module` ensures that the lab is a module whenever present. In Modal DL the lab therefore satisfies `possibly (not owl:Thing)` and `necessarily (not owl:Thing or Module)`. It cannot satisfy `necessarily Module`.

## Negation in Modal DL

Let $D=\bigcup_{w\in W}\Delta_w$. For every identity in $D$, evaluate the Boolean and modal operators by

$$
\begin{aligned}
\top^w&=\Delta_w, & \bot^w&=\varnothing, &(\neg C)^w&=D\setminus C^w,\\
(\Diamond C)^w&=\bigcup_{v\in W} C^v, &
(\Box C)^w&=\bigcap_{v\in W} C^v .
\end{aligned}
$$

Here $W$ is the S5 cluster. Intersection and union of classes are set intersection and union. Named classes, nominals and ordinary property restrictions have local extensions. An object can thus satisfy `not Module` in two ways. At a world where it is present it may lack the class. At a world where it is absent it is automatically outside every named class. Use `owl:Thing and not Module` for the first case alone.

In the two-world example, $\neg\top$ has extension $\{y\}$ at the actual world and $\{x\}$ at the other. It has no **present** witness anywhere. The actual object $x$ nevertheless satisfies $\Diamond\neg\top$. A return step from the other world can also see $x$ at the point, so $x$ satisfies $\Diamond(\neg\top\sqcap\Diamond\top)$.

A class inclusion at $w$ tests $\Delta_w\cap C^w\subseteq B^w$. Satisfiability asks for a member of $\Delta_{w_0}\cap C^{w_0}$. Consequently local equivalence need not survive substitution inside a modality. For example, $\neg\top$ and $\bot$ are locally equivalent, while $\Diamond\neg\top$ and $\Diamond\bot$ can differ. The [definitions and complement theorem](ModalDL/Presence/Semantics.lean) and [modal laws](ModalDL/Presence/Laws.lean) check the distinction.

## Compiling local existence

Give each identity a slot at every world of the auxiliary Modal DL interpretation. Use a private predicate $E$ for presence. Require $\top\sqsubseteq\exists U.E$ everywhere and assert $E(a)$ at the point for **every** name. The auxiliary $\top$ and $U$ range over all slots. Write $b(C)$ for evaluation on the shared carrier, $g(C)=E\sqcap b(C)$ for a local test and $h(C)=\neg(E\sqcap\neg b(C))$ for an implication from presence.

| Source | Auxiliary expression $b$ |
| --- | --- |
| $\top$, $\bot$ | $E$, $\bot$ |
| $A$, $\{a\}$ | $E\sqcap A$, $E\sqcap\{a\}$ |
| $C\sqcap B$, $C\sqcup B$ | $b(C)\sqcap b(B)$, $b(C)\sqcup b(B)$ |
| $\neg C$ | $\neg b(C)$ |
| $\exists r.C$, $\forall r.C$ | $E\sqcap\exists r.g(C)$, $E\sqcap\forall r.h(C)$ |
| $\bowtie k\,r.C$ | $E\sqcap(\bowtie k\,r.g(C))$ |
| $\Diamond C$, $\Box C$ | $\Diamond b(C)$, $\Box b(C)$ |

Self and data restrictions add $E$ at the subject. A has-value restriction uses a singleton filler. Apply $g$ to each side of an inclusion, to a key class, a class assertion or a query. Keep identity constraints and actual property assertions on their original arguments. The class $E$ binds again at a role endpoint, even when the filler is negated. No absent slot can contribute to a count.

Modal EL uses the positive fragment with local class tests and no negation or box. Its translation guards the operand of a diamond. In S4, a raw diamond label can travel back through a world where its object is absent. Conjoining $E$ when reading the public class preserves this inference without creating an occurrence.

Object domains and ranges constrain edges between present endpoints. In DL, express them as guarded inclusions. Functionality becomes $E\sqsubseteq({\leq}1\,r.E)$, using the inverse for inverse functionality. The input already requires these roles to be simple. In EL, give each distinct range expression $C$ one marker $M_C$. Use the ordinary range $M_C$ and $E\sqcap M_C\sqsubseteq g(C)$. Reusing the marker keeps inherited ranges identical at a chain head and its last property.

## Why both directions work

In the auxiliary Modal DL model take the union of the $E$ extensions as the public identity space. For each world, take its own $E$ extension as the local domain and restrict relations to present arguments. An unused slot outside the union cannot affect a test. Each test starts at a present subject, crosses worlds with the same identity, and follows properties only to present objects. Interpreting the names by their rigid identities gives the stipulated nominals. Induction gives the class translation in the table. Every remaining role path was an auxiliary path. Every matching key on present subjects and shared present targets was also an auxiliary match. This proves soundness even if the ordinary model has extra edges to absent slots.

Conversely, extend a public model with the missing identity slots. At each world choose a map $\pi$ onto its domain that fixes each present object. Map the other slots to a present named object if one exists, and otherwise to an arbitrary present object. Define the auxiliary relations by

$$
r'(x,y)\ \Longleftrightarrow\ r(\pi x,\pi y),\qquad
p'(x,v)\ \Longleftrightarrow\ p(\pi x,v).
$$

This also works for the universal and empty roles. A path projects to a path, so inclusions and chains survive. Reflexive edges are available on every slot. Extra copies cannot affect guarded counts. For a key with matching subjects, a present named object exists, so a common named target still projects to a present named target. In EL put every missing slot in every range marker and give present objects the intended range memberships. All point arguments are fixed. The resulting auxiliary model has the same answers.

The [common retraction](ModalEL/Retraction.lean) is used by both proofs. The [EL translation](ModalEL/Presence.lean) and [DL translation](ModalDL/Presence/Compile.lean) with its [converse](ModalDL/Presence/Padding.lean) give the semantic equivalences. The [Rust engine](../src/presence.rs) seeds a present point in each generated world. The [Java compiler](../protege/src/main/java/org/modalowl/Presence.java) can use a source class directly after adding $A\sqsubseteq E$. Both hide private symbols from the output. Modal DL keeps the presence predicate even in an empty signature, since an unnamed object can be absent.

## Complexity and persistence

The translation adds only polynomially much syntax. It leaves the role hierarchy unchanged. The [EL bounds](ModalEL/PresenceBounds.lean) and [range checks](ModalEL/PresenceProfile.lean) compose with the [pointed query reduction](pointed-membership.md). For DL the [binary programs](ModalDL/Presence/Encoding.lean) and [reductions](ModalDL/Presence/Reductions.lean) transfer the [complexity tables](ModalDL/Presence/Results.lean) in both directions. The [hierarchy proof](ModalDL/Presence/Hierarchy.lean) collects source names before translation.

Adding $\top\sqsubseteq\exists U.\{a\}$ for each name makes all named objects persist. For the earlier reading of modalities at occurrences alone, recursively change $\Diamond C$ to $\Diamond(\top\sqcap C')$ and $\Box C$ to $\Box(\neg\top\sqcup C')$, where $C'$ is the translated operand. The [reverse DL reduction](ModalDL/Presence/Persistence.lean) combines both changes and preserves consistency promises, role automata and class vocabulary. To impose constant domains directly in Modal DL, use $\top\sqsubseteq\Box\top$. This also forces every unnamed object to persist.
