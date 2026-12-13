import ModalDL.Certificate.Draw

namespace ModalDL.Certificate
open DL Roles Target Time Graph Balance Classical
variable {s : Sig} {m : Nat} {d : DataMap}
variable {l : Model s m d} {t : Theory s m} {b : Bank (Node s m)}

theorem evaluates (g : Real t (rel l)) (h : b.correct (target t)) (x : l.Obj)
    (a) (e : a ∈ terms t) : evaluate b (draw l t b x) a := by
  have u (c) (i : c ∈ terms t) : holds (draw l t b x).src c ↔ l.atC c x := paint_iff _ _ _ i
  cases a with
  | top => exact (u _ e).mpr trivial
  | bot => exact fun k => (u _ e).mp k
  | anchor | atom | data => exact trivial
  | neg a =>
    rw [evaluate,u _ e,u _ (inside e (by simp [parts])),Model.atC]
  | both a q | either a q =>
    rw [evaluate,u _ e,u _ (inside e (b:=a) (by simp [parts])),
      u _ (inside e (b:=q) (by simp [parts])),Model.atC]
  | self r =>
    rw [evaluate,u _ e,Model.atC,← rel_norm g.inv]
    exact (loop_iff ..).symm
  | ge k r a =>
    have i := inside (b:=a) e (by simp [parts])
    rw [evaluate,u _ e,hit_count l b g.inv x i]
    simp only [iff_true]
    exact picked_count e x
  | some r a =>
    have i := inside (b:=a) e (by simp [parts])
    rw [evaluate,u _ e,hit_count l b g.inv x i]
    simp only [iff_true]
    constructor
    · exact fun j => (picked_count e x).mp ((one_count _).mpr j)
    · intro j
      apply holds_start h g i
      intro y p
      exact iff_of_false (fun q => j ⟨y,(rel_norm g.inv ..).mp p,q⟩) (by decide)
  | only r a =>
    have i := inside (b:=a) e (by simp [parts])
    rw [evaluate,u _ e,hit_count l b g.inv x i]
    simp only [Bool.false_eq_true,iff_false]
    constructor
    · intro j
      apply (picked_count e x).mp
      apply (one_count _).mpr
      exact Classical.byContradiction fun k =>
        j (fun y p => Classical.byContradiction (fun q => k ⟨y,p,q⟩))
    · intro j
      exact holds_start h g i _ (fun y p => iff_of_true (j y ((rel_norm g.inv ..).mp p)) rfl)

theorem line (b : Bank (Node s m)) (g : Real t (rel l)) (h : l.sat t) (x y) {e : Edge}
    (v : ∀ a, has e a ↔ rel l a x y) : Line t b (paint l t b x) e (paint l t b y) := by
  refine ⟨(v _).mpr (g.top ..),?_,?_,carries t b l x y (fun a => (v a).mp)⟩
  · exact fun a r k p => (v a).mpr (g.rules a [r] k x y ⟨y,(v r).mp p,rfl⟩)
  intro r u
  cases r <;> try exact trivial
  exact fun i j => h _ u x y ((rel_norm g.inv ..).mp ((v _).mp i)) ((rel_norm g.inv ..).mp ((v _).mp j))

theorem good_edge (b : Bank (Node s m)) (g : Real t (rel l)) (h : l.sat t) (x i)
    (u : i ∈ (draw l t b x).list) : Good t b (draw l t b x) i := by
  obtain ⟨y,k,rfl⟩ := List.mem_map.mp u
  refine ⟨fun a => (label_iff l x y _).trans ((g.inv a x y).trans (label_iff l y x _).symm),
    line b g h x y (label_iff l x y),line b g h y x (label_iff l y x),?_⟩
  intro p c e
  cases c <;> try exact trivial
  rename_i n r a
  intro j v
  have ne := ((picked_iff ..).mp k).2
  have z : x ∉ picked l t y := fun k => p (decide_eq_true k)
  apply (paint_iff _ _ _ e).mpr
  have ia : a ∈ terms t := inside e (by simp [parts])
  exact full e ne ⟨(rel_norm g.inv ..).mp ((label_iff l y x _).mp j),
    (paint_iff l b x ia).mp v⟩ z

theorem actual_data (b : Bank (Node s m)) (h : l.sat t) (x) :
    DataOK t d (paint l t b x) (fun f => l.field f x) := by
  have e (p) : dat (d:=d) (fun f => l.field f x) p = l.dat p x := by cases p <;> rfl
  constructor
  · intro a k
    cases a <;> try exact trivial
    all_goals simp only [dataAx,e]; exact h _ k x
  intro c k
  cases c <;> try exact trivial
  rw [dataTest,paint_iff _ _ _ k,e,Model.atC]

theorem allowed (g : Real t (rel l)) (h : l.sat t) (k : b.correct (target t)) (x) :
    Allowed t b d (draw l t b x) := by
  refine ⟨fun a e => (loop_iff l b t x _).mpr (g.rules a [] e _ _ rfl),
    line b g h x x (loop_iff l b t x),
    fun r => (loop_iff l b t x _).trans ((g.inv r x x).trans (loop_iff ..).symm),
    good_edge b g h x,holds_start k g (bot t) x (fun y e => (g.bot _ _ e).elim),
    holds_final t b l x,evaluates g k x,?_,⟨_,actual_data b h x⟩⟩
  intro a e
  cases a <;> try exact trivial
  · rename_i c f
    exact fun p => (paint_iff _ _ _ (root e (by simp [roots]))).mpr
      (h _ e x ((paint_iff _ _ _ (root e (by simp [roots]))).mp p))
  · exact fun p => (function_iff l _).mp (h _ e) x
      ((paint_iff _ _ _ (root e (by simp [roots]))).mp p)

noncomputable def original (sym : symmetric ∈ t) (h : l.sat t) (k : b.correct (target t)) :
    (system t b d).Model where
  X := l.Obj
  v := draw l t b
  wire := network l t b
  length := by intro x; rw [length]; exact picked_length ..
  legal := allowed (real sym h) h k
  pair := fun x y => carries t b l x y (by rintro _ rfl; exact trivial)
  unique := fun x y p q => Eq.trans (show x=l.anchor from (paint_iff l b x (anchor t)).mp p)
    (Eq.symm ((paint_iff l b y (anchor t)).mp q))
  exists_obj := by
    rintro _ ⟨c,(rfl|e),rfl⟩
    · exact ⟨l.anchor,(paint_iff l b _ (anchor t)).mpr rfl⟩
    · obtain ⟨x,p⟩ := h _ e
      exact ⟨x,(paint_iff l b x (root e (by simp [roots]))).mpr p⟩

def colours (t : Theory s m) (b : Bank (Node s m)) := masks key (keys t b)

theorem extract (sym : symmetric ∈ t) (h : l.sat t) (k : b.correct (target t)) :
    let n := System.colCount (colours t b).length (degree t)
    let a := (pairs s m).length
    ∃ z, (system t b d).Accept z ∧ z.length ≤ records n a (degree t) ∧
      Sheet.short z (bits n a (degree t)) ∧
      (∀ w ∈ z, w.1.src.raw ∈ colours t b ∧ ∀ j ∈ w.1.list, j.edge ∈ pairs s m ∧ j.dest.raw ∈ colours t b) := by
  dsimp only
  obtain ⟨z,g,p,u,a⟩ := (original sym h k).certificate
    (us:=colours t b) (es:=pairs s m) (fun _ => record_mem ..) (edge_mem l t b)
  refine ⟨z,g,p,u,?_⟩
  intro w hw
  obtain ⟨x,e⟩ := a _ hw
  change w.1.map Class.raw=draw l t b x at e
  refine ⟨?_,?_⟩
  · change (w.1.map Class.raw).src ∈ _
    rw [e]
    exact record_mem ..
  · intro j k
    have i : (⟨j.dest.raw,j.edge,j.joint⟩ : Item) ∈ (w.1.map Class.raw).list :=
      List.mem_map_of_mem k
    rw [e] at i
    obtain ⟨y,_,r⟩ := List.mem_map.mp i
    exact ⟨congrArg Arrow.edge r ▸ label_mem l x y,
      (show (point l t b x y).dest=j.dest.raw from congrArg Arrow.dest r) ▸
        (show (point l t b x y).dest ∈ colours t b from record_mem ..)⟩

end ModalDL.Certificate
