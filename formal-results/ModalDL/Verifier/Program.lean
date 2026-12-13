import ModalDL.Verifier.Global

/-! Assemble the graph and data verifiers. No well-formedness or
size promise is imposed on the certificate in the soundness theorem. -/
namespace ModalDL.Verifier
open DL Roles Target Time Prog Decision Certificate Graph Balance
variable {s : Sig} {m : Nat} {t : Theory s m} {b : Bank (Node s m)}
  {x u y : D} {p q v : Prog} {d : Datatypes} {f : Nat → Nat}

def facts (xs : Prog) := map xs current.left
def validate (v p xs : Prog) :=
  bothTrue (global p (facts xs)) (allIn xs (checkedRow v (outer p) current))

def program (v : Prog) :=
  save (Normalize.table (maxDegree copy.left) copy.right) (validate v copy.left.left current)

def Pass (v : Prog) (t : Theory s m) (b : Bank (Node s m)) (u : D)
    (xs : Book (degree t)) :=
  Global t b (xs.map Prod.fst) ∧ ∀ i ∈ xs, CheckedRow v t b u i

theorem validate_eval {xs : Book (degree t)}
    (h : p.run x=input t b u) (k : q.run x=.seq Code.decorated xs) :
    Yes (validate v p q) x (Pass v t b u xs) := by
  have g : (facts q).run x=.seq Code.entry (xs.map Prod.fst) := map_to k (fun _ _ => rfl)
  exact (global_eval h g).and (all_ok k (fun i _ => checkedRow_eval v (out h) rfl))

theorem program_eval (v : Prog) (t : Theory s m) (b : Bank (Node s m)) (u y : D) :
    Yes (program v) (.pair (input t b u) y) (Pass v t b u (Read.table (degree t) y)) := by
  rw [Yes,program,run_save]
  have h : copy.left.run (.pair (input t b u) y) = input t b u := rfl
  have k : copy.right.run (.pair (input t b u) y)=y := rfl
  rw [Normalize.table_eval (maxDegree_eval h) k]
  exact validate_eval (p:=copy.left.left) (q:=current) (v:=v)
    (x:=.pair (.pair (input t b u) y) (.seq Code.decorated (Read.table (degree t) y))) rfl rfl

theorem sound (hv : Verifies v f .single (capacity d)) (g : OrdinaryProfile t)
    (h : b.correct (target t)) (k : (program v).run (.pair (input t b u) y)=.num 1) :
    Consistent (d u) t := by
  obtain ⟨w,e⟩ := (program_eval v t b u y).mp k
  apply recover g h (z:=(Read.table (degree t) y).map Prod.fst)
  apply accept_iff.mpr
  refine ⟨w,?_⟩
  intro j hj
  obtain ⟨i,k,rfl⟩ := List.mem_map.mp hj
  exact structural_iff.mpr ⟨(e i k).1,Data.correct hv (e i k).2⟩

theorem accepts {xs : Book (degree t)} (h : Pass v t b u xs) :
    (program v).run (.pair (input t b u) (.seq Code.decorated xs))=.num 1 := by
  apply (program_eval ..).mpr
  rw [Read.table_eq]
  exact h

open Classical in
theorem decorate {n : Nat} {xs : Code.Sheet (degree t)}
    (k : (system t b (d u)).Accept xs) (hv : Verifies v f .single (capacity d))
    (hf : Polynomial f) (h : u.mass ≤ n) (l : (D.seq D.num (Values.ranges t)).mass ≤ n)
    (w : (D.seq Enc.field (Values.fields t)).mass ≤ n) (j : degree t ≤ 2^n) :
    ∃ ys, Pass v t b u ys ∧ ys.map Prod.fst=xs ∧ ∀ z ∈ ys, z.2.mass ≤ Data.cost f n := by
  obtain ⟨g,o⟩ := accept_iff.mp k
  have e (a) (i : a ∈ xs) := Data.complete hv hf h l w j (structural_iff.mp (o _ i)).2
  let add (a) := (a,if i : a ∈ xs then (e a i).choose else .num 0)
  have cert (a) (i : a ∈ xs) : Data.Certified v t u a.1.src.raw (add a).2 ∧
      (add a).2.mass ≤ Data.cost f n := by
    simpa only [add,dif_pos i] using (e a i).choose_spec
  have fst : (xs.map add).map Prod.fst=xs := by simp [add,Function.comp_def]
  refine ⟨xs.map add,⟨by rw [fst]; exact g,?_⟩,fst,?_⟩
  · intro a k
    obtain ⟨z,i,rfl⟩ := List.mem_map.mp k
    exact ⟨(structural_iff.mp (o _ i)).1,(cert _ i).1⟩
  · intro a k
    obtain ⟨z,i,rfl⟩ := List.mem_map.mp k
    exact (cert _ i).2

end ModalDL.Verifier
