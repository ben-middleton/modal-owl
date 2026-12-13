import ModalDL.Circuit.Program

/-! A nondeterministic driver. It first initializes an encoded pair,
then calls any number of deterministic generators and finally runs
a verifier. A generator never changes the input component. -/
namespace ModalDL.Circuit
open Time Stack

inductive Action
  | zero
  | digit (b : Bool)
  | combine

inductive Mode
  | start
  | build (a : Action)
  | test

instance : Finite Action :=
  ⟨[.zero,.digit false,.digit true,.combine],by
    rintro (_|⟨_|_⟩|_) <;> simp⟩

instance : Finite Mode :=
  ⟨.start :: .test :: (Finite.all Action).map Mode.build,by intro i; cases i <;> simp⟩

def expand {A : Type} (s : Triple A) : Option Bool → A
  | none => s.1
  | some false => s.2.1
  | some true => s.2.2

def triple {A : Type} (s : Option Bool → A) : Triple A := (s none,s (some false),s (some true))

@[simp] theorem inv_expand {A} (s : Triple A) : triple (expand s) = s := rfl
@[simp] theorem inv_triple {A} (s : Option Bool → A) : expand (triple s) = s := by
  funext i; cases i with
  | none => rfl
  | some i => cases i <;> rfl

abbrev Engine := Mode → Controller

namespace Engine
variable (c : Engine)

inductive State
  | ready | check | yes
  | busy (i : Mode) (q : (c i).Q)

instance : Finite (State c) :=
  ⟨.ready :: .check :: .yes :: (Finite.all Mode).flatMap
    (fun i => (Finite.all (c i).Q).map (State.busy i)),by
      intro z
      cases z with
      | busy i q =>
        apply List.mem_cons_of_mem; apply List.mem_cons_of_mem; apply List.mem_cons_of_mem
        exact List.mem_flatMap.mpr ⟨i,Finite.mem i,List.mem_map_of_mem (Finite.mem q)⟩
      | _ => simp⟩

def leave : Mode → State c
  | .test => .check
  | _ => .ready

def state (i : Mode) (q : Option (c i).Q) : State c :=
  q.elim (leave c i) (State.busy i)

inductive Step : State c → Heads → Edits → State c → Prop where
  | begin (i : Mode) (h) : i≠.start → Step .ready h skip (.busy i (c i).begin)
  | go (i : Mode) {q h a r} : (c i).step q h=(a,r) → Step (.busy i q) h a (state c i r)
  | halt {h} : top h=true → Step .check h skip .yes

def machine : Machine where
  Q := State c
  Γ := Sym
  I := Option Bool
  finiteQ := inferInstance
  finiteΓ := inferInstance
  finiteI := inferInstance
  input := none
  symbol := some
  begin := .busy .start (c .start).begin
  accept q := q=.yes
  rule q h a r := Step c q (triple h) (triple a) r

def config (q : State c) (s : Tapes) : (machine c).Config := (q,expand s)

theorem updated (s : Tapes) (a : Edits) :
    (machine c).update (expand s) (expand a) = expand (edit s a) := by
  funext i
  change Option Bool at i
  cases i with
  | none => rfl
  | some i => cases i <;> rfl

theorem heads (s : Tapes) :
    triple ((machine c).read (expand s) 0) = read s := by
  simp only [triple,Machine.read,expand,read,List.head?_eq_getElem?]
  rfl

def raw (w : Word) : Tapes := (w.map some,[],[])

theorem load (w : Word) : (machine c).load w = expand (raw w) := by
  funext i
  change Option Bool at i
  cases i with
  | none => simp [Machine.load,machine,raw,expand]
  | some b => cases b <;> simp [Machine.load,machine,raw,expand]

variable {c}
theorem transition {s : Tapes} {q r : State c} {a : Edits} (h : Step c q (read s) a r) :
    (machine c).transition (config c q s) (config c r (edit s a)) := by
  refine ⟨expand a,.inl ?_,(updated c s a).symm⟩
  change Step c q (triple ((machine c).read (expand s) 0)) a r
  rw [heads]
  exact h

theorem run {i : Mode} {q r : Option (c i).Q} {s t : Tapes} {n}
    (h : (c i).Path q s n r t) : (machine c).Run n (config c (state c i q) s)
      (config c (state c i r) t) := by
  induction h with
  | refl => exact .done _
  | next a _ ih => exact .step (transition (.go i a)) ih

end Engine
end ModalDL.Circuit
