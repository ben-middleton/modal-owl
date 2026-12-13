import ModalDL.Certificate.Directory

namespace ModalDL.Certificate
open DL Roles Target Time Enc Regex.Emit
variable {s : Sig} {m : Nat}

theorem guard_inj (g h : Guard s) : guard g=guard h ↔ g=h := by
  cases g; cases h; simp [Enc.guard,fin_inj]

theorem atom_inj (a b : Atom s m) : atom a=atom b ↔ a=b := by
  cases a <;> cases b <;> simp [atom,D.tag,fin_inj,column_inj,guard_inj]

theorem letter_inj (a b : Letter s m) : Enc.letter a=Enc.letter b ↔ a=b := by
  cases a <;> cases b <;> simp [Enc.letter,D.tag,fin_inj,column_inj]

theorem op_inj (a b : Target.Op s m) : op a=op b ↔ a=b := by
  cases a <;> cases b <;> simp [op,D.tag,letter_inj]

theorem field_inj (a b : Data s) : field a=field b ↔ a=b := by
  cases a with
  | none => cases b with
    | none => simp
    | some b => cases b <;> simp [field,D.tag]
  | some a =>
    cases b with
    | none => cases a <;> simp [field,D.tag]
    | some b => cases a <;> cases b <;> simp [field,D.tag,guard_inj,fin_inj]

set_option maxHeartbeats 600000 in
theorem concept_inj (a b : C s m) : concept a=concept b ↔ a=b := by
  suffices h : concept a=concept b → a=b from ⟨h,congrArg concept⟩
  induction a generalizing b <;> cases b <;>
    simp [concept,Enc.leaf,Enc.unary,D.node,D.tag,atom_inj,op_inj,field_inj] <;>
    (intros; repeat' first | assumption | constructor | solve_by_elim)

inductive Bit (s : Sig) (m : Nat)
  | term (c : C s m)
  | self (a : Node s m)
  | watch (a : Node s m) (c : C s m) (v : Bool) (q : D)

def key : Bit s m → D
  | .term c => .tag 0 (concept c)
  | .self a => .tag 1 (orient a)
  | .watch a c v q => .tag 2 (.pair (orient a) (.pair (concept c) (.pair (switch v) q)))

theorem key_inj (a b : Bit s m) : key a=key b ↔ a=b := by
  have e (v w) : switch v=switch w ↔ v=w := ⟨switch_inj _ _,congrArg _⟩
  cases a <;> cases b <;> simp [key,D.tag,e,concept_inj,orient_inj]

def stateNames (b : Bank (Node s m)) (a : Node s m) : List D :=
  let M := b.machine a
  let f := b.name a
  f M.start :: (M.final.map f ++ M.arcs.flatMap (fun r => [f r.src,f r.dst]))

def keys (t : Theory s m) (b : Bank (Node s m)) :=
  (terms t).map Bit.term ++ (alphabet s m).map Bit.self ++
    (alphabet s m).flatMap fun a => (terms t).flatMap fun c =>
      [false,true].flatMap fun v => (stateNames b a).map (Bit.watch a c v)

variable {t : Theory s m} {b : Bank (Node s m)} {a : Node s m}

theorem includes_key {c q} (i : c ∈ terms t) (j : b.name a q ∈ stateNames b a) (v) :
    Bit.watch a c v (b.name a q) ∈ keys t b :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨a,mem_alphabet a,List.mem_flatMap.mpr
    ⟨c,i,List.mem_flatMap.mpr ⟨v,by cases v <;> simp,List.mem_map_of_mem j⟩⟩⟩)

theorem arc_names {r} (e : r ∈ (b.machine a).arcs) :
    b.name a r.src ∈ stateNames b a ∧ b.name a r.dst ∈ stateNames b a := by
  constructor <;> exact List.mem_cons_of_mem _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨r,e,by simp⟩))

end ModalDL.Certificate
