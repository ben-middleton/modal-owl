import ModalDL.Graph.Converse

/-! Split small colour classes into individual labels. Every other
class has enough representatives for the cyclic allocation. -/
namespace ModalDL.Graph
open DL Balance Classical
noncomputable section

def shades (m : Nat) := m+m*m+1
structure Class (U : Type) (m : Nat) where
  raw : U
  colour : Fin (shades m)
  number : Fin (quota m+1)

namespace Class
variable {U X : Type} {m : Nat} {u : X → U} {c : X → Fin (shades m)}

def one (z : Class U m) := z.number.val ≠ 0
def names (us : List U) (m : Nat) :=
  us.flatMap fun a => (List.finRange (shades m)).flatMap fun i =>
    (List.finRange (quota m+1)).map (Class.mk a i)

theorem mem_names {us : List U} {z : Class U m} (e : z.raw ∈ us) : z ∈ names us m :=
  List.mem_flatMap.mpr ⟨_,e,List.mem_flatMap.mpr
    ⟨_,fin_mem z.colour,List.mem_map.mpr ⟨_,fin_mem z.number,rfl⟩⟩⟩

theorem names_length (us : List U) (m) :
    (names us m).length ≤ us.length*(shades m*(quota m+1)) :=
  flat_le _ _ _ (fun a => by
    simpa only [List.length_finRange] using
      flat_le (List.finRange (shades m)) (fun i => (List.finRange (quota m+1)).map
        (Class.mk (m:=m) a i)) (quota m+1) (by simp))

def group (u : X → U) (c : X → Fin (shades m)) (x y) := u y=u x ∧ c y=c x

def serial (n : Nat) (p : X → Prop) (h : ¬Count n p) (x : X) (e : p x) : Fin (n+1) :=
  let xs := (bounded h).choose
  have l : xs.length<n := Nat.lt_of_not_ge fun z => h (((bounded h).choose_spec.count _).mpr z)
  have k : x ∈ xs := ((bounded h).choose_spec.exact _).mpr e
  ⟨xs.idxOf x+1,Nat.succ_lt_succ (Nat.lt_trans (List.idxOf_lt_length k) l)⟩

theorem serial_inj {n : Nat} {p : X → Prop} {x y} (h : ¬Count n p) (e : p x) (f : p y)
    (k : serial n p h x e=serial n p h y f) : x=y := by
  have a := Nat.succ.inj (congrArg (Fin.val (n:=n+1)) k)
  have i := (bounded h).choose_spec
  exact (at_idx ((i.exact _).mpr e)).symm.trans ((congrArg (List.get (bounded h).choose)
    (Fin.ext a)).trans (at_idx ((i.exact _).mpr f)))

def mark (n : Nat) (p : X → Prop) (x : X) (e : p x) :=
  if h : Count n p then (0 : Fin (n+1)) else serial n p h x e

def assign (u : X → U) (c : X → Fin (shades m)) (x : X) : Class U m :=
  ⟨u x,c x,mark (quota m) (group u c x) x ⟨rfl,rfl⟩⟩

theorem split (p : X → Prop) {x} (e : p x) (n) :
    (mark n p x e).val = 0 ↔ Count n p := by
  rw [mark]; split <;> simp_all [serial]

theorem equal (x y) (p : group u c x y) : group u c y=group u c x := by
  funext z; simp [group,p.1,p.2]

theorem singleton (x y) (h : one (assign u c x)) (e : assign u c x=assign u c y) : x=y := by
  have l : ¬Count (quota m) (group u c x) := fun k => h ((split _ _ _).mpr k)
  have k : group u c x y := ⟨congrArg raw e.symm,congrArg colour e.symm⟩
  have z := congrArg number e
  have eq := equal _ _ k
  simp only [assign] at z
  have same {p q : X → Prop} (x y) (a : p x) (b : q y)
      (g : ¬Count (quota m) p) (v : q=p)
      (w : mark (quota m) p x a=mark (quota m) q y b) : x=y := by
    subst q
    rw [mark,mark,dif_neg g,dif_neg g] at w
    exact serial_inj g a b w
  exact same _ _ _ _ l eq z

theorem plentiful (x) (h : ¬one (assign u c x)) :
    Count (quota m) (fun y => assign u c y=assign u c x) := by
  have e : (assign u c x).number.val=0 := not_not.mp h
  have k : Count (quota m) (group u c x) := (split _ _ _).mp e
  refine count_mono (fun y p => ?_) k
  have z : (assign u c y).number.val=0 := (split _ _ _).mpr
    (show Count _ _ by rw [equal _ _ p]; exact k)
  have n : (assign u c y).number=(assign u c x).number := Fin.ext (z.trans e.symm)
  exact congrArg (fun w => Class.mk (u y) (c y) w) n |>.trans
    (by rw [p.1,p.2]; rfl)

end Class
end
end ModalDL.Graph
