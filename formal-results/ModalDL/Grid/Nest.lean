import ModalDL.Grid.Reduction
import ModalDL.Automaton.Scan

namespace ModalDL.Grid.Build
open Code DL Time Prog Compiler
variable {n : Nat}

def wrap (p : C n) (r : Name n) : C n := .neg (.ex (.fwd r) (.neg p))

theorem folded (p : C n) (rs : List (Name n)) : List.foldl wrap p rs.reverse = along p rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [List.reverse_cons,List.foldl_append,ih]
    rfl

def room (r : Name n) := D.pair (Enc.fin r) (.num (2^64))

theorem mass_room (r : Name n) : (room r).mass = 66+(Enc.fin r).mass := by
  simp only [room,D.mass,Nat.log2_two_pow]; omega

theorem wrapped_size (p : C n) (r : Name n) :
    (Enc.bare (wrap p r)).mass ≤ (Enc.bare p).mass + (room r).mass := by
  rw [mass_room]
  simp only [wrap,Enc.bare,Enc.role,Enc.unary,Enc.fin,D.node,D.tag,D.mass,
    Nat.log2_zero]
  have := Nat.log2_le_self 4
  have := Nat.log2_le_self 6
  omega

theorem accumulated (p : C n) (ys) :
    (Enc.bare (List.foldl wrap p ys)).mass ≤ (Enc.bare p).mass + total (fun r => (room r).mass) ys := by
  induction ys generalizing p with
  | nil => exact Nat.le_refl _
  | cons r ys ih =>
    have := ih (wrap p r)
    have := wrapped_size p r
    rw [List.foldl_cons,total_cons]
    omega

def nestStep := unary 4 (num 0) (unary 6 (tag 0 copy.left) (unary 4 (num 0) copy.right))

def nest (path seed : Prog) :=
  let xs := reverseList path
  let pad := both seed (map xs (both current (num (2^64))))
  scan xs seed pad nestStep

theorem nest_eval {f u : Prog} {x} {v : List (Name n)} {c : C n}
    (k : f.run x = .seq Enc.fin v) (e : u.run x = Enc.bare c) :
    (nest f u).run x = Enc.bare (along c v) := by
  rw [← folded]
  refine scan_eval (op:=wrap) (enc:=Enc.bare) (reverse_eval k) e (fun _ _ => rfl) ?_
  intro ys zs h
  have p : (map (reverseList f) (both current (num (2^64)))).run x =
      D.seq room v.reverse := map_eval _ _ _ _ _ _ (reverse_eval k) (fun _ _ => rfl)
  have z : (D.seq Enc.fin zs).mass ≤ (D.seq room zs).mass := by
    clear h
    induction zs with
    | nil => exact Nat.le_refl _
    | cons r zs ih =>
      rw [D.seq,D.mass,D.seq,D.mass,mass_room]
      omega
  rw [run_both,p,e,h,D.mass,D.mass]
  have a := accumulated c ys
  have t := D.seq_append room ys zs
  rw [D.seq_mass room ys] at t
  omega

end ModalDL.Grid.Build
