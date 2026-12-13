import ModalDL.Regular

/-! Preservation of simplicity at each use in the input and output
syntax, including the arguments of keys and queries. -/
namespace ModalDL.Roles
open DL Target
variable {s : Sig} {m : Nat} {A M : Type}

def safe (S : Role s → Prop) : Term s A M → Prop
  | .self r => S r
  | .ge _ r c => S r ∧ safe S c
  | .neg c | .modal _ c | .ex _ c => safe S c
  | .conj a b => safe S a ∧ safe S b
  | _ => True

def legal (S : Role s → Prop) : RoleLaw s → Prop
  | .apart a b => S a ∧ S b
  | _ => True

structure Base (rs : List (RoleLaw s)) (S : Role s → Prop) : Prop where
  regular : Regular Role.inv (source rs)
  simple : Simple Role.inv (source rs) S
  top : ¬S .top
  bot : ¬S .bot
  apart : ∀ r ∈ rs, legal S r

structure Valid (t : Task s (Term s A M)) (S : Role s → Prop) : Prop extends Base t.roles S where
  roots : ∀ c ∈ t.roots, safe S c

def Profile (t : Task s (Term s A M)) := ∃ S, Valid t S

def clean (S : Node s m → Prop) : C s m → Prop
  | .self r => S (norm r)
  | .ge _ r c => S (norm r) ∧ clean S c
  | .neg c | .some _ c | .only _ c => clean S c
  | .both c d | .either c d => clean S c ∧ clean S d
  | _ => True

def checked (S : Node s m → Prop) : Ax s m → Prop
  | .sub c d => clean S c ∧ clean S d
  | .nonempty c => clean S c
  | .apart r u => S (norm r) ∧ S (norm u)
  | .func r => S (norm r)
  | _ => True

structure Admissible (l : Theory s m) (S : Node s m → Prop) : Prop where
  regular : Regular Node.inv (target l)
  simple : Simple Node.inv (target l) S
  top : ¬S .universal
  bot : ¬S (.base .bot)
  uses : ∀ a ∈ l, checked S a
  symmetry : Target.symmetric ∈ l

def OrdinaryProfile (l : Theory s m) := ∃ S, Admissible l S

variable {S : Role s → Prop} {t : Input s}

theorem body_safe (c : Expr s) (h : safe S c) (e) (g : e ∈ bodies c) : safe S e := by
  induction c with
  | neg _ ih | ex _ _ ih => exact ih h g
  | ge _ _ _ ih => exact ih h.2 g
  | conj a b ih jh =>
    rcases List.mem_append.mp g with l|r
    · exact ih h.1 l
    · exact jh h.2 r
  | modal a _ ih =>
    rcases List.mem_cons.mp g with rfl|l
    · cases a <;> exact h
    · exact ih h l
  | _ => contradiction

theorem index_safe (xs : List (Expr s)) (c) : safe S (index xs c) := by
  unfold index; split <;> exact trivial

theorem flat_safe (xs : List (Expr s)) (c) (h : safe S c) : safe S (flat xs c) := by
  induction c with
  | label i => exact nomatch i
  | modal a c =>
    cases a with
    | dia => exact index_safe xs c
    | box => exact index_safe xs (.neg c)
  | ge _ _ _ ih => exact ⟨h.1,ih h.2⟩
  | conj _ _ ih jh => exact ⟨ih h.1,jh h.2⟩
  | ex _ _ ih | neg _ ih => exact ih h
  | _ => exact h

structure Suitable (u : Flat s m) (S : Role s → Prop) : Prop extends Valid u.task S where
  body : ∀ i, safe S (u.body i)

theorem compile_valid (h : Valid t S) : Suitable (compile t) S := by
  refine ⟨⟨h.toBase,?_⟩,?_⟩
  · intro c hc
    simp only [compile,Task.map_roots,List.mem_map] at hc
    obtain ⟨a,ha,rfl⟩ := hc
    exact flat_safe _ a (h.roots _ ha)
  · intro i
    obtain ⟨c,hc,k⟩ := List.mem_flatMap.mp ((mem_distinct ..).mp ((table t).get_mem i))
    exact flat_safe _ _ (body_safe c (h.roots _ hc) _ k)

theorem translate_safe (c : Plain s m) (h : safe S c) :
    clean (allow S) (translate c) := by
  induction c with
  | modal a => exact nomatch a
  | ge _ _ _ ih =>
    rw [translate,clean,norm_relabel]
    exact ⟨h.1,ih h.2⟩
  | self => rw [translate,clean,norm_relabel]; exact h
  | neg _ ih | ex _ _ ih => exact ih h
  | conj _ _ ih jh => exact ⟨ih h.1,jh h.2⟩
  | _ => exact trivial

theorem clean_every (T : Node s m → Prop) (cs : List (C s m)) :
    clean T (C.every cs) ↔ ∀ c ∈ cs, clean T c := by
  induction cs <;> simp [C.every,clean, *]

theorem clean_any (T : Node s m → Prop) (cs : List (C s m)) :
    clean T (C.any cs) ↔ ∀ c ∈ cs, clean T c := by
  induction cs <;> simp [C.any,clean, *]

theorem role_legal (r) (h : legal S r) : checked (allow (m:=m) S) (roleRule r) := by
  cases r with
  | incl _ r => cases r <;> simp [roleRule,checked,clean]
  | apart =>
    rw [roleRule,checked,norm_relabel,norm_relabel]
    exact h

theorem layout_legal : ∀ a ∈ layout s m, checked (allow S) a := by
  simp only [layout,digitRules,nameRules,carry,List.forall_mem_append,List.forall_mem_cons,
    List.forall_mem_flatMap,List.forall_mem_map]
  simp [first,checked,clean,clean_every,centre,digit,tag,norm,forward,allow]

theorem data_legal (u : Flat s m) : ∀ a ∈ dataRules u, checked (allow S) a := by
  have data (f : P s → Data s) (b) : checked (allow (m:=m) S) (dataLaw f b) :=
    by cases b <;> exact trivial
  simp only [dataRules,List.forall_mem_append,List.forall_mem_flatMap,
    List.forall_mem_map,data,forall_const,true_implies,sampleRules,shadowRules]
  simp [checked,clean,ask,centre,enabled]

namespace Suitable
variable {u : Flat s m} (h : Suitable u S)
include h

theorem root (c) (g : c ∈ u.task.roots) : clean (allow S) (translate c) :=
  translate_safe c (h.roots c g)

theorem key : ∀ a ∈ keyRules u, checked (allow S) a := by
  simp only [keyRules,List.forall_mem_flatMap,List.forall_mem_map]
  intro k hk i _ j _
  have := h.root k.cls (List.mem_append_right _ (List.mem_map_of_mem hk))
  simp [keyRule,checked,clean,centre,via,shared,tag,enabled,clean_every,clean_any,this]

theorem sub : ∀ a ∈ subRules u, checked (allow S) a := by
  simp only [subRules,List.forall_mem_append,List.forall_mem_map,checked]
  constructor
  · intro p hp
    exact ⟨h.root _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_append_left _ (List.mem_map_of_mem hp)))),
      h.root _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_append_right _ (List.mem_map_of_mem hp))))⟩
  · exact fun i _ => ⟨translate_safe _ (h.body i),trivial⟩

theorem wanted_ok (cs) (hc : ∀ c ∈ cs, c ∈ u.task.roots) : checked (allow S) (wanted cs) := by
  simp only [wanted,checked,clean_every,List.forall_mem_map,centre,clean,true_and]
  exact fun c g => h.root c (hc c g)

theorem reach : ∀ a ∈ demands u, checked (allow S) a := by
  simp only [demands,List.forall_mem_flatMap]
  intro i _
  have := translate_safe _ (h.body i)
  simp only [demand,carry,List.forall_mem_append,List.forall_mem_cons,List.forall_mem_flatMap]
  simp [flag,checked,clean,tag,this]

theorem pack_valid : Admissible (pack u) (allow S) := by
  refine ⟨pack_regular _ h.regular,?_,id,h.bot,?_,by simp [pack]⟩
  · rw [target_packed]
    exact extend_simple h.simple h.top
  · simp only [pack,List.forall_mem_append,List.forall_mem_cons,List.forall_mem_map]
    refine ⟨⟨⟨⟨⟨⟨⟨layout_legal,data_legal u⟩,h.key⟩,fun r hr => role_legal r (h.apart r hr)⟩,
      h.sub⟩,?_⟩,h.reach⟩,h.wanted_ok _ (fun _ => u.task.here_mem),
      h.wanted_ok _ (fun _ => u.task.there_mem),trivial,by simp⟩
    simp only [uniform,List.forall_mem_flatMap,List.forall_mem_append,List.forall_mem_map]
    simp [globalAt,flag,tag,checked,clean]

end Suitable

theorem reduce_profile (h : Profile t) : OrdinaryProfile (reduce t) := by
  obtain ⟨_,e⟩ := h
  exact ⟨_,(compile_valid e).pack_valid⟩

end ModalDL.Roles
