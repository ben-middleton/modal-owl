import ModalDL.Certificate.Trace
import ModalDL.OWL.Axioms

/-! Local checks for an ordinary input equipped with a correct
dictionary of automata. Loops are inspected separately from edges
to other vertices. A one-sided request cannot add a missing witness
to an upper bound at the other end. -/
namespace ModalDL.Certificate
open DL Roles Target Time Graph Balance
variable {s : Sig} {m : Nat}
variable (t : Theory s m) (b : Bank (Node s m))

abbrev Item := Arrow D Edge
def row (z : Local) : List Item := ⟨z.src,loopAt z.src,true⟩ :: z.list

def query (r : Target.Op s m) (c : C s m) (v : Bool) (i : Item) :=
  has i.edge (norm r) ∧ (holds i.dest c ↔ v=true)

def disjoint (e : Edge) : Ax s m → Prop
  | .apart a b => has e (norm a) → has e (norm b) → False
  | _ => True

def passive (u : D) (l : Edge) (z : D) : C s m → Prop
  | c@(.ge _ r f) => has l (norm r) → holds z f → holds u c
  | _ => True

structure Line (u : D) (e : Edge) (z : D) : Prop where
  top : has e (Node.universal (s:=s) (m:=m))
  unit : ∀ a r, target t a [r] → has e r → has e a
  apart : ∀ ax ∈ t, disjoint e ax
  carry : transfer t b u (has e) z

structure Good (z : Local) (i : Item) : Prop where
  inverse : ∀ a : Node s m, has i.edge a.inv ↔ has (marked i.edge) a
  forward : Line t b z.src i.edge i.dest
  back : Line t b i.dest (marked i.edge) z.src
  counted : i.joint≠true → ∀ c ∈ terms t, passive i.dest (marked i.edge) z.src c

noncomputable def evaluate (z : Local) : C s m → Prop
  | .top => holds z.src (C.top (s:=s) (m:=m))
  | .bot => ¬holds z.src (C.bot (s:=s) (m:=m))
  | .anchor | .atom _ | .data .. => True
  | c@(.neg a) => holds z.src c ↔ ¬holds z.src a
  | c@(.both a f) => holds z.src c ↔ holds z.src a ∧ holds z.src f
  | c@(.either a f) => holds z.src c ↔ holds z.src a ∨ holds z.src f
  | c@(.self r) => holds z.src c ↔ has (loopAt z.src) (norm r)
  | c@(.ge k r f) => holds z.src c ↔ k ≤ takeCount (row z) (query r f true)
  | c@(.some r f) =>
    (holds z.src c → 1 ≤ takeCount (row z) (query r f true)) ∧
    (¬holds z.src c → start b z.src (norm r) f false)
  | c@(.only r f) =>
    (¬holds z.src c → 1 ≤ takeCount (row z) (query r f false)) ∧
    (holds z.src c → start b z.src (norm r) f true)

def checkAx (u : D) : Ax s m → Prop
  | .sub a f => holds u a → holds u f
  | .func r => ¬holds u (.ge 2 r .top)
  | _ => True

/-- A data row has one subject. The finite check for existence of such
a row is developed separately. -/
def dat {d : DataMap} (f : Field s → d.Val → Prop) : Data s → d.Val → Prop
  | some p => f p
  | none => fun _ => False

def dataAx {d : DataMap} (f : Field s → d.Val → Prop) : Ax s m → Prop
  | .dsub p q => ∀ v, dat (d:=d) f p v → dat (d:=d) f q v
  | .dapart p q => ∀ v, dat (d:=d) f p v → dat (d:=d) f q v → False
  | .drange p j => ∀ v, dat (d:=d) f p v → d.mem j v
  | _ => True

def dataTest {d : DataMap} (u : D) (f : Field s → d.Val → Prop) : C s m → Prop
  | c@(.data k p i) => holds u c ↔ Count k (fun v => dat (d:=d) f p v ∧ d.mem i v)
  | _ => True

def DataOK (d : DataMap) (u : D) (f : Field s → d.Val → Prop) :=
  (∀ a ∈ t, dataAx (d:=d) f a) ∧ (∀ c ∈ terms t, dataTest (d:=d) u f c)

structure Allowed (d : DataMap) (z : Local) : Prop where
  self : ∀ r, target t r [] → has (loopAt z.src) r
  line : Line t b z.src (loopAt z.src) z.src
  inverse : ∀ r : Node s m, has (loopAt z.src) r.inv ↔ has (loopAt z.src) r
  edges : ∀ i ∈ z.list, Good t b z i
  reject : start b z.src (.base .bot) .bot true
  finish : final t b z.src
  concepts : ∀ c ∈ terms t, evaluate b z c
  laws : ∀ a ∈ t, checkAx z.src a
  data : ∃ f, DataOK t d z.src f

def wanted (p : D → Prop) := ∃ c, (c=.anchor ∨ Ax.nonempty c ∈ t) ∧ p=fun u => holds u c

def system (d : DataMap) : Graph.System D Edge where
  m := degree t
  pos := positive t
  rev := revEdge
  allowed := Allowed t b d
  coexist u z := transfer t b u (fun a => a=.universal) z
  anchor u := holds u (C.anchor (s:=s) (m:=m))
  wishes := wanted t

theorem function_iff {d : DataMap} (l : Model s m d) (r : Target.Op s m) :
    l.holds (.func r) ↔ ∀ x, ¬l.atC (.ge 2 r .top) x := by
  simp only [Model.holds,Model.atC,and_true,OWL.atMostOne,OWL.Functional]

end ModalDL.Certificate
