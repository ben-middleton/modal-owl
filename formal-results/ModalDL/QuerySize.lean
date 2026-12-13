import ModalDL.Size

namespace ModalDL.DL
variable {s : Sig} {m : Nat} {A M : Type}

theorem Term.all_bound (xs : List (Term s A M)) {b : Nat} (h : ∀ c ∈ xs, c.units ≤ b) :
    (Term.allOf xs).units ≤ 2 + xs.length * (1+b) := by
  induction xs with
  | nil => simp [Term.allOf,Term.units]
  | cons x xs ih =>
    have := h x (List.mem_cons_self ..)
    have := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    rw [Term.allOf,Term.units,List.length_cons,Nat.succ_mul]
    omega

theorem Term.any_bound (xs : List (Term s A M)) {b : Nat} (h : ∀ c ∈ xs, c.units ≤ b) :
    (Term.anyOf xs).units ≤ 3 + xs.length * (4+b) := by
  induction xs with
  | nil => simp [Term.anyOf,Term.bot,Term.units]
  | cons x xs ih =>
    have := h x (List.mem_cons_self ..)
    have := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    simp only [Term.anyOf,Term.disj,Term.units,List.length_cons,Nat.succ_mul]
    omega

theorem Term.polarity_bound (c : Term s A M) (b) : (c.polarity b).units ≤ 1+c.units := by
  cases b <;> simp [Term.polarity,Term.units]

def weight (p : Term s A M × Term s A M) := p.1.units + p.2.units

theorem size_as_sum (t : Task s (Term s A M)) :
    t.size = t.structureSize + total Term.units t.here + total Term.units t.there +
      total weight t.sub + total (fun k => k.cls.units) t.keys := by
  have h (ps : List (Term s A M × Term s A M)) :
      total Term.units (ps.map Prod.fst) + total Term.units (ps.map Prod.snd) = total weight ps := by
    induction ps with
    | nil => simp
    | cons p ps ih => simp only [List.map_cons,total_cons,weight] at *; omega
  unfold Task.size Task.roots
  simp only [total_append,h,total_map Term.units Key.cls]
  omega

namespace Query

theorem pattern_bound (s : Sig) (t : Bits m) :
    (pattern (s := s) t).units ≤ 2 + m * 4 := by
  refine Nat.le_trans (Term.all_bound _ (b:=3) ?_) ?_
  · intro c hc
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hc
    exact Term.polarity_bound _ _
  · simp

theorem named_bound (s : Sig) (m : Nat) :
    (named s m).units ≤ 3 + s.names * 6 := by
  refine Nat.le_trans (Term.any_bound _ (b:=2) ?_) ?_
  · intro c hc
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hc
    exact Nat.le_refl _
  · simp

theorem permitted_bound (g : Diagram s.names m) :
    (permitted g).units ≤ 10 + s.names*6 + 2^m*(6+m*4) := by
  have bits := Term.any_bound (((vectors m).filter g.allowed).map (pattern (s:=s)))
    (b:=2 + m*4) (by
      intro c hc
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hc
      exact pattern_bound _ _)
  rw [List.length_map] at bits
  have h := List.length_filter_le g.allowed (vectors m)
  rw [Elimination.vectors_length] at h
  have b := Nat.mul_le_mul_right (6+m*4) h
  rw [← Nat.add_assoc, show 4+2=6 by decide] at bits
  have := named_bound s m
  simp only [permitted,Term.disj,Term.units]
  omega

theorem guards_length (t : Flat s m) (g : Diagram s.names m) :
    (guards t g).length = 1+m+s.names+s.names*s.names := by
  have h (as : List (Fin s.names)) :
      (as.flatMap fun a => (List.finRange s.names).map fun b =>
          (person (m:=m) a,(person (m:=m) b).polarity (g.same a b))).length = as.length * s.names := by
    induction as <;> simp [Nat.succ_mul,Nat.add_comm, *]
  simp [guards,h]; omega

theorem guard_entry (t : Flat s m) (g : Diagram s.names m)
    (p) (hp : p ∈ guards t g) :
    weight p ≤ (20 + 11*t.size) * (1+2^m) := by
  have h := t.sig_bound
  unfold Sig.size at h
  have q := t.slot_bound
  have z := Nat.mul_le_mul_left (2^m) (show 6 + m*4 ≤ 20 + 11*t.size by omega)
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm (20+11*t.size)]
  unfold weight
  simp only [guards,List.mem_append,List.mem_singleton,List.mem_map,List.mem_flatMap] at hp
  rcases hp with ((rfl|⟨i,_,rfl⟩)|⟨a,_,rfl⟩)|⟨a,_,b,_,rfl⟩
  · have := permitted_bound g
    simp only [Term.units]; omega
  · have := t.body_bound i
    simp only [Term.units]; omega
  · have := pattern_bound s (g.fixed a)
    simp only [person,Term.units]; omega
  · have key := Term.polarity_bound (person (m:=m) b) (g.same a b)
    simp only [person,Term.units] at *; omega

theorem obligation_bound (t : Flat s m) (q) :
    total Term.units (obligation t q) ≤ 12 + 11*t.size := by
  have h := t.sig_bound
  unfold Sig.size at h
  have a := t.slot_bound
  have b := size_as_sum t.task
  have c : t.task.size ≤ t.size := Nat.le_add_right ..
  cases q with
  | point | goal => simp only [obligation]; omega
  | named i j =>
    have := t.body_bound j
    simp only [obligation,total_cons,total_nil,person,Term.units]
    omega
  | other u j =>
    have := t.body_bound j
    have := pattern_bound s u
    have := named_bound s m
    simp only [obligation,total_cons,total_nil,Term.units]
    omega

def poly (n : Nat) := 12 + 12*n + (1+n+n+n*n)*(20+11*n)

theorem local_bound (t : Flat s m) (g : Diagram s.names m) (q : Need s.names m) :
    (localTest t g q).size ≤ poly t.size * (1+2^m) := by
  have h := t.sig_bound
  unfold Sig.size at h
  have a := t.slot_bound
  have b := size_as_sum t.task
  have c : t.task.size ≤ t.size := Nat.le_add_right ..
  have st : (localTest t g q).structureSize = t.task.structureSize := rfl
  have gd := total_bound weight (guard_entry t g)
  rw [guards_length] at gd
  have le : 1+m+s.names+s.names*s.names ≤ 1+t.size+t.size+t.size*t.size :=
    Nat.add_le_add (by omega) (Nat.mul_le_mul (by omega) (by omega))
  have bound := Nat.le_trans gd (Nat.mul_le_mul_right _ le)
  have extra := obligation_bound t q
  rw [size_as_sum,st]
  simp only [localTest,total_nil,total_append,poly]
  rw [Nat.add_mul (12+12*t.size), Nat.mul_assoc (1+t.size+t.size+t.size*t.size)]
  have := Nat.le_mul_of_pos_right (12+12*t.size) (show 0 < 1+2^m from Nat.add_pos_left (by decide) _)
  omega

theorem poly_mono {a b : Nat} (h : a ≤ b) : poly a ≤ poly b :=
  Nat.add_le_add (by omega) (Nat.mul_le_mul (Nat.add_le_add (by omega)
    (Nat.mul_le_mul h h)) (by omega))

/-- Statement of the deterministic bound on the decoded task. Neither
the number of calls nor the query-size bound assumes a finite-model
property or a time bound on the ordinary solver. -/
theorem reduction (t : Input s) (d : DataMap) (check : Task s (Plain s (table t).length) → Bool)
    (ok : ∀ g q, check (localTest (compile t) g q) = true ↔ Ordinary (localTest (compile t) g q) d) :
    let result := Elimination.run (oracle (compile t) check)
    let n := s.names
    let j := (table t).length
    let L := t.size
    (result.any Prod.fst = true ↔ Holds t d) ∧
    (result.map Prod.snd).sum ≤ 2^(n*n + j*n) * ((2^j+1) * (2 + n*j + 2^j*j)) ∧
    n ≤ L ∧ j ≤ L ∧ ∀ g q, (localTest (compile t) g q).size ≤
      poly (2*L+L*(2*L)) * (1+2^j) := by
  have h := t.sig_bound
  unfold Sig.size at h
  exact ⟨decide t d check ok,Elimination.run_bound _,by omega,table_length t,
    fun g q => Nat.le_trans (local_bound _ g q)
      (Nat.mul_le_mul_right _ (poly_mono (compile_bound t)))⟩

end Query
end ModalDL.DL
