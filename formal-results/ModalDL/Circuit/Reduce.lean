import ModalDL.Circuit.Scan

namespace ModalDL.Circuit
open Time DL

def op3 (step : D → D → D → D) (v : D) :=
  step v.left.left v.right v.left.right

def advance (step : D → D → D → D) (s y : D) :=
  D.pair s.left (step s.left y s.right)

theorem advance_fast {step} (body : computes (op3 step)) :
    computes (fun v => advance step v.left v.right) :=
  (Fast.refl D.word).leftD.leftD.fork body

theorem advance_eq {step : D → D → D → D} {f : D → List D → D}
    (cons : ∀ e a ys, f e (a::ys) = step e a (f e ys)) (e : D) (xs : List D) :
    xs.foldl (advance step) (.pair e (f e [])) = .pair e (f e xs.reverse) := by
  rw [← List.reverse_reverse xs,List.foldl_reverse]
  generalize xs.reverse = zs
  rw [List.reverse_reverse]
  induction zs with
  | nil => rfl
  | cons y ys ih => rw [List.foldr_cons,ih,cons]; rfl

variable {I : Type} {x : I → Word} {a b : I → D}

theorem Fast.reduce (l : Fast x (fun i => (a i).word)) (env : Fast x (fun i => (b i).word))
    (f : D → List D → D) (step : D → D → D → D)
    (cons : ∀ e t ys, f e (t::ys) = step e t (f e ys))
    (zero : Fast x (fun i => (f (b i) []).word)) (body : computes (op3 step))
    {p} (hp : Polynomial p) (bound : ∀ e ys,
      (f e ys).mass ≤ p (1+e.mass+(D.seq id ys).mass)) :
    Fast x (fun i => (f (b i) (a i).list).word) := by
  obtain ⟨u,hu,ku⟩ := l.massBound
  obtain ⟨v,hv,kv⟩ := env.massBound
  have budget := Polynomial.add (.add (.const 1) hv) (hp.comp (.add (.add (.const 1) hv) hu))
  have h (i : I) (ys zs : List D)
      (hz : (D.seq id (a i).list.reverse).list=ys++zs) :
      (ys.foldl (advance step) (.pair (b i) (f (b i) []))).mass ≤
        1+v (x i).length+p (1+v (x i).length+u (x i).length) := by
    rw [advance_eq cons,D.mass]
    refine Nat.add_le_add (Nat.add_le_add_left (kv i) _) (Nat.le_trans (bound ..) (hp.mono ?_))
    simp only [D.list_seq,List.map_id] at hz
    rw [length_rev]
    have a₁ := length_rev (a i).list
    rw [hz] at a₁
    have := D.seq_append id ys zs
    have := (D.seq id zs).pos
    have := Nat.le_trans (a i).normalize (ku i)
    have := kv i
    omega
  apply (l.revD.scan (env.fork zero) (advance step) (advance_fast body) budget h).rightD.congr
  intro i
  simp [advance_eq cons]

theorem Fast.constantD (x : I → Word) (d : D) : Fast x (fun _ => d.word) :=
  Fast.const _ _

theorem Fast.nil (x : I → Word) : Fast x (fun _ => (D.num 0).word) :=
  Fast.constantD x (.num 0)

theorem Fast.normal (l : Fast x (fun i => (a i).word)) :
    Fast x (fun i => (D.seq id (a i).list).word) :=
  l.revD.revD.congr fun i => by simp

theorem Fast.appendD (l : Fast x (fun i => (a i).word)) (r : Fast x (fun i => (b i).word)) :
    Fast x (fun i => (D.seq id ((a i).list++(b i).list)).word) := by
  apply l.reduce r (fun e ys => D.seq id (ys++e.list)) (fun _ => D.pair)
    (fun _ _ _ => rfl) r.normal ((Fast.refl D.word).rightD.fork (Fast.refl D.word).leftD.rightD)
    .var
  intro e ys
  have := D.seq_append id ys e.list
  have := e.normalize
  simp only [id_eq]; omega

theorem Fast.concat (l : Fast x (fun i => (a i).word)) :
    Fast x (fun i => (D.join (a i).list).word) := by
  apply l.reduce (nil x) (fun _ => D.join)
    (fun _ t s => D.seq id (t.list++s.list)) _ (nil x)
    ((Fast.refl D.word).rightD.appendD (Fast.refl D.word).leftD.rightD) .var
  · intro e ys
    have := D.join_bound ys
    simp only [id_eq]; omega
  · intro e a ys
    simp [D.join]

end ModalDL.Circuit
