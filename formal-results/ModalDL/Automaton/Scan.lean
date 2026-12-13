import ModalDL.Time.Total

/-! Iteration over a list with a specified workspace. The padding
argument supplies a space bound only. Neither its data nor its length
is used in the step function, or to set the number of iterations. -/
namespace ModalDL.Time.Prog
variable {A B : Type}

def reverseStep := both copy.left.right (both copy.left.left copy.right)
def reverseList (xs : Prog) :=
  (after (loop reverseStep) (both xs (both xs (num 0)))).right

theorem reverse_iter (f : A → D) (xs ys : List A) {space}
    (h : (D.pair (.seq f xs) (.seq f ys)).mass ≤ space) :
    iterate reverseStep.run space xs.length (.pair (.seq f xs) (.seq f ys)) =
      .pair (.num 0) (.seq f (xs.reverse ++ ys)) := by
  induction xs generalizing ys with
  | nil => rfl
  | cons a xs ih =>
    have e : (D.pair (.seq f xs) (.seq f (a::ys))).mass ≤ space := by
      simp only [D.seq,D.mass] at *
      omega
    rw [List.length_cons,iterate]
    change iterate _ _ _ (fit _ (.pair (.seq f xs) (.seq f (a::ys)))) = _
    rw [fit,if_pos e,ih _ e,List.reverse_cons,List.append_assoc]
    rfl

theorem reverse_eval {xs : Prog} {x f} {l : List A} (h : xs.run x = .seq f l) :
    (reverseList xs).run x = D.seq f l.reverse := by
  rw [reverseList,run_right,run_after,run_both,run_both,h,run_num,run,D.snd,D.fst,
    D.list_seq,List.length_map]
  have e := reverse_iter f l [] (space:=(D.pair (.seq f l) (.pair (.seq f l) (.num 0))).mass)
    (by simp only [D.seq,D.mass]; omega)
  simp only [D.seq,List.append_nil] at e
  rw [e,D.snd]

def shift (step : Prog) :=
  both copy.left.right (after step (both copy.left.left copy.right))

def paddedClock (xs pad : Prog) := map xs pad.outer

def scan (xs initial pad step : Prog) :=
  (after (loop (shift step)) (both (paddedClock xs pad) (both xs initial))).right

theorem clock_size {xs : Prog} {x f} {l : List A} (h : xs.run x = .seq f l) (pad : Prog) :
    ((paddedClock xs pad).run x).list.length = l.length ∧
    (l ≠ [] → (pad.run x).mass ≤ ((paddedClock xs pad).run x).mass) := by
  have e : (paddedClock xs pad).run x = D.seq (fun _ => pad.run x) l :=
    map_eval _ _ _ _ _ _ h (fun _ _ => rfl)
  rw [e,D.list_seq,List.length_map]
  refine ⟨rfl,?_⟩
  cases l with
  | nil => simp
  | cons i l =>
    intro _
    exact D.seq_member (fun _ => pad.run x) (List.mem_cons_self (a:=i) (l:=l))

theorem scan_iter {f : A → D} {enc : B → D} {op : B → A → B} {step : Prog}
    (xs : List A) (a : B) {space : Nat}
    (run : ∀ b i, step.run (.pair (f i) (enc b)) = enc (op b i))
    (bound : ∀ ys zs, xs = ys ++ zs →
      (D.pair (.seq f zs) (enc (ys.foldl op a))).mass ≤ space) :
    iterate (shift step).run space xs.length (.pair (.seq f xs) (enc a)) =
      .pair (.num 0) (enc (xs.foldl op a)) := by
  induction xs generalizing a with
  | nil => rfl
  | cons i xs ih =>
    have e := bound [i] xs rfl
    rw [List.foldl_cons,List.foldl_nil] at e
    rw [List.length_cons,iterate,List.foldl_cons]
    change iterate _ _ _ (fit _ (.pair (.seq f xs) (step.run (.pair (f i) (enc a))))) = _
    rw [run,fit,if_pos e]
    exact ih _ (fun ys zs h => bound (i::ys) zs (by rw [List.cons_append,h]))

theorem scan_eval {xs seed pad step : Prog} {x : D} {f : A → D} {l}
    (h : xs.run x = .seq f l) {enc : B → D} {a : B} (e : seed.run x = enc a)
    {op : B → A → B} (run : ∀ b i, step.run (.pair (f i) (enc b)) = enc (op b i))
    (bound : ∀ ys zs, l = ys ++ zs →
      (D.pair (.seq f zs) (enc (ys.foldl op a))).mass ≤ (pad.run x).mass) :
    (scan xs seed pad step).run x = enc (l.foldl op a) := by
  rw [scan,run_right,run_after,run_both,run_both,h,e,Prog.run,D.snd,D.fst,(clock_size h pad).1]
  by_cases g : l = []
  · subst l; rfl
  · rw [scan_iter _ _ run, D.snd]
    intro ys zs k
    exact Nat.le_trans (bound ys zs k) (Nat.le_trans ((clock_size h pad).2 g) (by rw [D.mass]; omega))

end ModalDL.Time.Prog
