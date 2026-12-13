import ModalDL.Demand.Phase

namespace ModalDL.Demand
variable {n m : Nat} {p : Problem n m} {v : Plan n m}
  {pool : Types m} {check : Check n m}

def restart (check : Check n m) (v : Plan n m) : Nat → Types m → Bool
  | 0, _ => false
  | k+1, pool =>
    match phase check v pool (cost pool [] (roots v)+1) [] (roots v) with
    | .success => true
    | .failure => false
    | .exclude t => restart check v k (pool.erase t)

theorem restart_correct (ok : Correct p check) {k} (h : pool.length < k) :
    restart check v k pool=true ↔ Possible p v pool := by
  induction k generalizing pool with
  | zero => omega
  | succ k ih =>
    have g := phase_correct (v:=v) (pool:=pool) ok Progress.start (Nat.lt_succ_self _)
    rw [restart]
    split
    · rename_i e
      rw [e] at g
      exact iff_of_true rfl g
    · rename_i e
      rw [e] at g
      exact iff_of_false Bool.false_ne_true g
    · rename_i t e
      rw [e] at g
      have a := List.length_erase_of_mem g.1
      have b : pool ≠ [] := List.ne_nil_of_mem g.1
      rw [← List.length_pos_iff] at b
      exact (ih (pool:=pool.erase t) (by omega)).trans g.2

def solve (check : Check n m) (v : Plan n m) :=
  restart check v (2^m+1) (vectors m)

theorem solve_correct (ok : Correct p check) :
    solve check v=true ↔ ∃ X, Solution p v X := by
  rw [solve,restart_correct ok (by rw [Elimination.vectors_length]; omega)]
  exact ⟨fun ⟨X,g,_⟩ => ⟨X,g⟩,fun ⟨X,g⟩ => ⟨X,g,fun _ _ => mem_vectors _⟩⟩

/-- The preliminary feasibility test uses the unrestricted local
problems for the roots alone. -/
def localTest (check : Check n m) (v : Plan n m) :=
  (roots v).all (fun q => check v (vectors m) [] q .broad)

theorem feasible_of_solution (ok : Correct p check) {X} (h : Solution p v X) :
    localTest check v=true := by
  rw [localTest,List.all_eq_true]
  intro q g
  obtain ⟨s,b,w,_⟩ := h.1 q g
  exact (ok ..).mpr ⟨s,b,w,fun _ _ => mem_vectors _,trivial⟩

theorem no_modal {p : Problem n 0} {run : Check n 0}
    (ok : Correct p run) (v : Plan n 0) :
    localTest run v=true ↔ ∃ X, Solution p v X := by
  constructor
  · intro h
    rw [localTest,List.all_eq_true] at h
    refine ⟨fun _ => True,⟨?_,fun _ _ i => nomatch i⟩⟩
    intro q g
    obtain ⟨s,b,w,_⟩ := (ok ..).mp (h q g)
    exact ⟨s,b,w,fun _ _ => trivial⟩
  · exact fun ⟨_,g⟩ => feasible_of_solution ok g

/-- Relaxing rigidity keeps positive bits supported. The witness
object may now be a named or an unnamed occurrence at will. -/
def relaxed (n m : Nat) : Plan n m := ⟨false,[],[]⟩

theorem relax (c : Cluster p) : ∃ X, Solution p (relaxed n m) X := by
  let X : Family m := fun t => ∃ w x, p.bits (c.state w) x=t
  have use (w) (q) (h : target p (relaxed n m) (c.state w) q) :
      valid p (relaxed n m) X q :=
    ⟨_,⟨by simp [relaxed],(c.admits w).refl⟩,h,fun x _ => ⟨w,x,rfl⟩⟩
  refine ⟨X,?_,?_⟩
  · intro q h
    simp only [relaxed,roots,List.map_nil,List.append_nil,
      List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · exact use c.point .point c.here
    · exact use c.witness .goal c.there
  · rintro _ ⟨w,x,rfl⟩ i hi
    obtain ⟨u,y,e,g⟩ := (c.diamond w x i).mp hi
    exact use u _ ⟨y,by simp [free,relaxed],(c.same_bits w u x y e).symm,g⟩

end ModalDL.Demand
