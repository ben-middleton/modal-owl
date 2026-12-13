import ModalDL.Grid.Fill
import ModalDL.OWL.Axioms

namespace ModalDL.Grid
open DL Lower

def Mark.id : Mark → Nat
  | .start => 0 | .finish => 1 | .sink => 2 | .origin => 3
  | .west => 4 | .blank => 5 | .input false => 6 | .input true => 7
  | .digit false => 8 | .digit true => 9 | .carryIn false => 10 | .carryIn true => 11
  | .tile n => 12+2*n | .index n => 13+2*n

def Mark.read : Nat → Mark
  | 0 => .start | 1 => .finish | 2 => .sink | 3 => .origin
  | 4 => .west | 5 => .blank | 6 => .input false | 7 => .input true
  | 8 => .digit false | 9 => .digit true | 10 => .carryIn false | 11 => .carryIn true
  | n+12 => if n%2=0 then .tile (n/2) else .index (n/2)

@[simp] theorem Mark.read_id (p : Mark) : read p.id=p := by
  cases p with
  | tile n => rw [id,Nat.add_comm,read]; simp
  | index n => rw [id,show 13+2*n=2*n+1+12 by omega,read]
               split <;> first | omega | (congr 1; omega)
  | digit d | carryIn d | input d => cases d <;> rfl
  | _ => rfl

namespace Code
variable {n : Nat}

def sig (n : Nat) : Sig := ⟨1,0,3*(n+2),0⟩
abbrev Name (n : Nat) := R (sig n)
abbrev C (n : Nat) := Concept (sig n)
abbrev M (n : Nat) := Model (sig n)
abbrev Sub (n : Nat) := C n × C n

def offset : Step → Nat
  | none => 0 | some false => 1 | some true => 2

theorem offset_lt (s : Step) : offset s < 3 := by
  rcases s with _|(_|_) <;> decide

theorem offset_inj (s t) (h : offset s=offset t) : s=t := by
  rcases s with _|(_|_) <;> rcases t with _|(_|_) <;> cases h <;> rfl

def slot (i : Fin (n+2)) (s : Step) : Name n :=
  ⟨3*i.val+offset s,by
    change _ < 3*(n+2)
    have := offset_lt s
    omega⟩

theorem slot_inj {i j : Fin (n+2)} {s t} (h : slot i s=slot j t) : i=j ∧ s=t := by
  have e := congrArg Fin.val h
  have := offset_lt s
  have := offset_lt t
  simp only [slot] at e
  exact ⟨Fin.ext (by omega),offset_inj _ _ (by omega)⟩

def base (n : Nat) (s : Step) : Name n := slot 0 s
def power (i : Fin (n+1)) : Name n := slot i.castSucc none
def mixed (i : Fin (n+1)) (d : Bool) : Name n := slot i.succ (some d)
def last (n : Nat) := Fin.last n

def site (m : M n) : Site where
  X := m.Obj
  anchor := m.name ⟨0,by exact Nat.zero_lt_succ 0⟩
  edge := fun s => m.edge (base n s)
  label := fun p => m.atom p.id

def compile (n : Nat) : F → C n
  | .top => .top
  | .corner => .nom ⟨0,by exact Nat.zero_lt_succ 0⟩
  | .atom p => .atom p.id
  | .neg p => .neg (compile n p)
  | .both p q => .conj (compile n p) (compile n q)
  | .some s p => .ex (.fwd (base n s)) (compile n p)
  | .unique s => .neg (.ge 2 (.rev (base n s)) .top)

theorem formula (m : M n) (p) (x) : m.holds (compile n p) x ↔ (site m).truth p x := by
  induction p generalizing x with
  | unique s =>
    rw [compile,Model.holds,Model.holds,Site.truth]
    have e := OWL.atMostOne (fun (_ : Unit) y => (site m).edge s y x)
    have k : (¬Count 2 (fun y => (site m).edge s y x)) ↔
        ∀ y z, (site m).edge s y x → (site m).edge s z x → y=z :=
      ⟨fun h => e.mp (fun _ => h) (),fun h => e.mpr (fun _ => h) ()⟩
    refine Iff.trans (not_congr (count_congr 2 ?_)) k
    intro y
    exact ⟨fun h => h.1,fun h => ⟨h,trivial⟩⟩
  | some s p ih =>
    simp only [compile,Model.holds,Site.truth,ih]
    rfl
  | neg p ih => exact not_congr (ih x)
  | both p q ih jh => exact and_congr (ih x) (jh x)
  | _ => rfl

end Code
end ModalDL.Grid
