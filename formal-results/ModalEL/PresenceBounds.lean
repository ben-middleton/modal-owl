import ModalEL.Presence

/-! Polynomial size and preservation of the range condition for the public
presence translation, before the pointed and ordinary-query reductions. -/
namespace ModalEL.Presence
variable {v : Vocabulary}

theorem guard_size (c : Expr v) : (guard c).nodes ≤ 3*c.nodes := by
  induction c <;> simp [guard,E,Expr.nodes] <;> omega

private def weight (xs : List (OWLAxiom v)) := (xs.map OWLAxiom.nodes).sum + xs.length
private def size (xs : List (Statement v)) := (xs.map Statement.nodes).sum + xs.length

private theorem append (xs ys : List (OWLAxiom v)) : weight (xs ++ ys) = weight xs + weight ys := by
  simp only [weight,List.map_append,List.length_append,sumAppend]
  omega

private theorem lower_size (tab : List (Expr v)) (ss : List (Statement v)) :
    weight ((ss.flatMap (lower tab)).map OWLAxiom.core) ≤ 8 * size ss := by
  induction ss with
  | nil => simp [weight,size]
  | cons a ss ih =>
    rw [List.flatMap_cons,List.map_append,append]
    have localBound : weight ((lower tab a).map OWLAxiom.core) ≤ 8*(a.nodes+1) := by
      cases a <;> simp [weight,lower,E,OWLAxiom.nodes,Statement.nodes,Expr.nodes]
      all_goals first
        | omega
        | rename_i c e; have := guard_size c; have := guard_size e; omega
        | rename_i r c; have := guard_size c; omega
        | rename_i c rs ds; have := guard_size c; omega
    simp only [size,List.map_cons,List.sum_cons,List.length_cons] at ih ⊢
    omega

private theorem translate_size (tab : List (Expr v)) (ks : List (OWLAxiom v)) :
    weight (ks.flatMap (translate tab)) ≤ 8 * size (ks.flatMap OWLAxiom.normalize) + 3 * weight ks := by
  induction ks with
  | nil => simp [weight,size]
  | cons k ks ih =>
    have each : weight (translate tab k) ≤ 8 * size k.normalize + 3*(k.nodes+1) := by
      cases k <;> first
        | apply Nat.le_trans _ (Nat.le_add_right ..); exact lower_size tab _
        | simp [weight,translate,OWLAxiom.nodes] <;> omega
        | rename_i a c; have := guard_size c; simp [weight,translate,OWLAxiom.nodes] <;> omega
    rw [List.flatMap_cons,append,List.flatMap_cons]
    unfold size at *
    simp only [List.map_append,sumAppend,List.length_append]
    have cost : weight (k :: ks) = k.nodes + 1 + weight ks := by
      simp [weight]; omega
    rw [cost]
    omega

def budget (n : Nat) := 8 * normalizedBudget n + 8 * n + 8

theorem compile_size (o : OWLSource v) : (compile o).nodes ≤ budget o.nodes := by
  have extra : weight (setup v) = 7 + 5 * v.rigid := by
    have sum (xs : List (Fin v.rigid)) :
        ((xs.map (fun i => OWLAxiom.classMember (v:=v) (.inl i) E)).map OWLAxiom.nodes).sum =
          4 * xs.length := by
      induction xs <;> simp only [List.map_nil,List.map_cons,List.sum_nil,List.sum_cons,List.length_nil,
        List.length_cons,E,OWLAxiom.nodes,Expr.nodes] at * <;> omega
    simp only [weight,setup,List.map_cons,List.sum_cons,List.length_cons,sum,
      List.length_map,List.length_finRange]
    simp [OWLAxiom.nodes,Statement.nodes,E,Expr.nodes]
    omega
  have cost := translate_size o.normalize.expressions o.axioms
  have normal := normalize_size o
  have left := guard_size o.lhs
  have right := guard_size o.rhs
  change (guard o.lhs).nodes + (guard o.rhs).nodes + _ + _ + v.rigid + 1 ≤ _
  simp only [compile,OWLSource.nodes,OWLSource.normalize,Source.nodes,weight,size,budget,
    List.map_append,sumAppend,List.length_append] at normal cost extra ⊢
  omega

def sourceBudget (n : Nat) := normalizedBudget (budget n) + 8 * budget n + 12

theorem translation_bound (o : OWLSource v) (scope) :
    (Pointed.translate (compile o) scope).nodes ≤ sourceBudget o.nodes := by
  let src := Pointed.translate (compile o) scope
  have h := compile_size o
  have normal : normalizedBudget (compile o).nodes ≤ normalizedBudget (budget o.nodes) :=
    Nat.add_le_add h (Nat.mul_le_mul (Nat.mul_le_mul h (Nat.mul_le_mul_left 2
      (Nat.pow_le_pow_left (Nat.add_le_add_right h 1) _))) (by omega))
  have len : (compile o).axioms.length ≤ (compile o).nodes := by
    unfold OWLSource.nodes; omega
  have bound : src.nodes ≤ normalizedBudget (budget o.nodes) + 8 * budget o.nodes + 12 :=
    Nat.le_trans (Pointed.translation_bound (compile o) scope) (by omega)
  exact bound

end ModalEL.Presence
