import ModalDL.Time.Combinators
import ModalDL.Machines

/-! Encodings use distinct numeric tags for sums. A class node has
a tag with payload and two child fields. Missing children are zero.
Signature fields are directories of indices. In particular the size
of a directory is charged in full. -/
namespace ModalDL.Time.Enc
open DL D
variable {s : Sig} {A B M : Type} {m n : Nat}

def fin (i : Fin n) : D := .num i.val
def directory (n : Nat) := seq fin (List.finRange n)

theorem directory_eq (n) : directory n = indices n := by
  have e : (List.finRange n).map Fin.val = List.range n := by
    apply List.ext_getElem <;> simp
  rw [indices,← e,seq_map]
  rfl

def sig (s : Sig) : D :=
  pair (directory s.names) (pair (directory s.aux) (pair (directory s.roles) (directory s.props)))

def role : Role s → D
  | .fwd r => tag 0 (fin r)
  | .rev r => tag 1 (fin r)
  | .top => tag 2
  | .bot => tag 3

def person : Person s → D
  | .inl a => tag 0 (fin a)
  | .inr a => tag 1 (fin a)

def prop : P s → D
  | none => .num 0
  | some p => tag 1 (fin p)

def test (u : Test s) := pair (prop u.prop) (pair (num u.range) (num u.k))

def roleLaw : RoleLaw s → D
  | .incl w a => tag 0 (pair (seq role w) (role a))
  | .apart a b => tag 1 (pair (role a) (role b))

def dataLaw : DataLaw s → D
  | .sub p q => tag 0 (pair (prop p) (prop q))
  | .apart p q => tag 1 (pair (prop p) (prop q))
  | .range p i => tag 2 (pair (prop p) (num i))

def leaf (k : Nat) (p : D := num 0) : D := node (tag k p) (num 0) (num 0)
def unary (k : Nat) (p c : D) : D := node (tag k p) c (num 0)

def modality : Modality → Nat | .dia => 10 | .box => 11

def term (a : A → D) (b : M → Nat) : Term s A M → D
  | .top => leaf 0
  | .atom i => leaf 1 (.num i)
  | .label i => leaf 2 (a i)
  | .nom i => leaf 3 (person i)
  | .neg c => unary 4 (.num 0) (term a b c)
  | .conj c e => node (tag 5) (term a b c) (term a b e)
  | .ex r c => unary 6 (role r) (term a b c)
  | .ge k r c => unary 7 (pair (num k) (role r)) (term a b c)
  | .self r => leaf 8 (role r)
  | .data t => leaf 9 (test t)
  | .modal i c => unary (b i) (.num 0) (term a b c)

def expr : Expr s → D := term Empty.elim modality
def plain : Plain s m → D := term fin Empty.elim

def pairOf (f : A → D) (p : A × A) := pair (f p.1) (f p.2)
def key (f : A → D) (k : Key s A) :=
  pair (f k.cls) (pair (seq role k.obj) (seq prop k.dat))

def task (f : A → D) (t : Task s A) : D :=
  pair (seq roleLaw t.roles) (pair (seq dataLaw t.datas)
    (pair (seq (pairOf f) t.sub) (pair (seq (key f) t.keys)
      (pair (seq f t.here) (seq f t.there)))))

def input (t : Input s) := pair (sig s) (task expr t)
def flat (t : Flat s m) := pair (sig s)
  (pair (task plain t.task) (seq (fun i => plain (t.body i)) (List.finRange m)))

theorem fin_inj (a b : Fin n) : fin a = fin b ↔ a = b := by
  simp [fin,Fin.ext_iff]

@[simp] theorem role_inj (a b : Role s) : role a = role b ↔ a = b := by
  cases a <;> cases b <;> simp [role,tag,fin_inj]

@[simp] theorem person_inj (a b : Person s) : person a = person b ↔ a = b := by
  cases a <;> cases b <;> simp [person,tag,fin_inj]

@[simp] theorem prop_inj (a b : P s) : prop (s:=s) a = prop (s:=s) b ↔ a = b := by
  cases a <;> cases b <;> simp [prop,tag,fin_inj]

@[simp] theorem test_inj (a b : Test s) : test a = test b ↔ a = b := by
  cases a; cases b; simp [test]

theorem expr_inj (a b : Expr s) : expr a = expr b ↔ a = b := by
  suffices h : expr a = expr b → a = b from ⟨h,congrArg expr⟩
  unfold expr
  induction a generalizing b with
  | label i => exact nomatch i
  | modal k a ih =>
    cases k <;> cases b <;> simp [term,leaf,unary,node,tag,modality] <;>
      first | (rename_i j _; cases j <;> simp [modality] <;> exact ih _) | assumption
  | _ =>
    cases b <;> simp [term,leaf,unary,node,tag, *] <;>
      first | (rename_i j _; cases j <;> simp [modality]) |
        (intros; repeat' first | assumption | constructor | solve_by_elim)

end ModalDL.Time.Enc
