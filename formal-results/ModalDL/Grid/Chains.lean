import ModalDL.Grid.Names

/-! Only the three base roles occur in counting tests. Every inclusion
has two letters of strictly smaller number than its head. -/
namespace ModalDL.Grid.Code
open DL Lower Roles
variable {n : Nat}

def chain (x y z : Name n) : RoleLaw (sig n) := .incl [.fwd x,.fwd y] (.fwd z)
def both (x y z : Name n) := [chain x y z,chain y x z]
def first (n : Nat) (d : Bool) :=
  both (base n none) (base n (some d)) (mixed 0 d)

def level (i : Fin n) : List (RoleLaw (sig n)) :=
  let x := power (n:=n) i.castSucc
  [chain x x (power i.succ)] ++
  both x (mixed i.castSucc false) (mixed i.succ false) ++
  both x (mixed i.castSucc true) (mixed i.succ true)

def hierarchy (n) :=
  first n false ++ first n true ++ (List.finRange n).flatMap level

def rank : Role (sig n) → Nat
  | .fwd r | .rev r => r.val
  | .top | .bot => 0

def allowed : Role (sig n) → Prop
  | .fwd r | .rev r => r.val < 3
  | .top | .bot => False

def Proper (r : RoleLaw (sig n)) : Prop :=
  ∃ x y z, r=chain x y z ∧ x.val < z.val ∧ y.val < z.val ∧ 3 ≤ z.val

theorem proper_first (d) : ∀ r ∈ first n d, Proper r := by
  have k := offset_lt (some d)
  have z : offset none=0 := rfl
  simp [first,both]
  constructor <;> refine ⟨_,_,_,rfl,?_⟩ <;> simp [base,mixed,slot] <;> omega

theorem proper_level (i : Fin n) : ∀ r ∈ level i, Proper r := by
  simp [level,both]
  repeat' first | exact ⟨_,_,_,rfl,by simp [power,mixed,slot,offset]; omega⟩ | constructor

theorem proper : ∀ r ∈ hierarchy n, Proper r := by
  simp only [hierarchy,List.forall_mem_append,List.forall_mem_flatMap]
  exact ⟨⟨proper_first _,proper_first _⟩,fun i _ => proper_level i⟩

theorem strict {rs : List (RoleLaw (sig n))} (h : ∀ r ∈ rs, Proper r) {r w}
    (v : source rs r w) : Roles.Lower rank r w ∧ ¬allowed r ∧ w.length=2 := by
  obtain ⟨u,k,e⟩ := v
  obtain ⟨x,y,z,rfl,i,j,l⟩ := h u k
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    simp [Roles.Lower,allowed,rank,backwards,Role.inv,i,j,show ¬z.val<3 by omega]

theorem valid {rs : List (RoleLaw (sig n))} (h : ∀ r ∈ rs, Proper r) :
    Base rs allowed ∧ ∀ r ∈ rs, ordinaryLaw r := by
  refine ⟨⟨⟨rank,fun r => ?_,?_,fun _ _ v => .strict (strict h v).1⟩,
    ⟨fun r => ?_,fun _ _ v p => ((strict h v).2.1 p).elim⟩,id,id,?_⟩,?_⟩
  · cases r <;> rfl
  · intro a b v
    have := (strict h v).2.2
    simp at this
  · cases r <;> rfl
  · intro r hr
    obtain ⟨_,_,_,rfl,_⟩ := h r hr
    trivial
  · intro r hr
    obtain ⟨_,_,_,rfl,_⟩ := h r hr
    simp [chain,ordinaryLaw,plainRole]

theorem safe (p) : (compile n p).safe allowed := by
  induction p with
  | unique s => exact ⟨by simpa [allowed,base,slot] using offset_lt s,trivial⟩
  | neg _ ih | some _ _ ih => exact ih
  | both _ _ ih jh => exact ⟨ih,jh⟩
  | _ => trivial

end ModalDL.Grid.Code
