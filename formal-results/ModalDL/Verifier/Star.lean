import ModalDL.Verifier.Weights

namespace ModalDL.Verifier
open DL Time Prog Certificate Graph Balance
variable {n : Nat} {x : D} {p q r c : Prog} {z : Star (Class D n) Edge}
  {d : Class D n} {i : Arrow (Class D n) Edge}

theorem all_items {P : Arrow (Class D n) Edge → Prop}
    (h : p.run x=Code.star Code.tint z)
    (g : ∀ j ∈ z.list, Yes q (.pair x (Code.arrow Code.tint j)) (P j)) :
    Yes (allIn p.right q) x (∀ j, P (z.get j)) :=
  (all_ok (arrows h) g).congr
    ⟨fun f j => f _ (z.list.get_mem j),by
      rintro f a k; obtain ⟨j,rfl⟩ := List.mem_iff_get.mp k; exact f j⟩

def colourEq (a b : Prog) := eq a b
theorem sameColour {e} (h : p.run x=Code.tint d) (k : q.run x=Code.tint e) :
    Yes (colourEq p q) x (d=e) := equal_as Code.tint_inj h k

def asks (z c : Prog) := anyIn z.right (colourEq current.left (outer c))
theorem asks_eval (h : p.run x=Code.star Code.tint z) (e : c.run x=Code.tint d) :
    Yes (asks p c) x (z.asks d) := by
  refine (some_ok (arrows h) (P:=fun j => j.dest=d) (fun j _ => sameColour rfl (out e))).congr ?_
  constructor
  · rintro ⟨a,g,k⟩
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp g
    exact ⟨j,k⟩
  · exact fun ⟨j,k⟩ => ⟨_,z.list.get_mem j,k⟩

def sends (z c d e : Prog) :=
  bothTrue (colourEq z.left c) (anyIn z.right (bothTrue current.right.right
    (bothTrue (colourEq current.left (outer d)) (eq current.right.left (outer e)))))

theorem sends_eval {w : Class D n} {l : Edge} {a}
    (h : p.run x=Code.star Code.tint z) (k : c.run x=Code.tint w)
    (v : q.run x=Code.tint d) (g : a.run x=Code.edge l) :
    Yes (sends p c q a) x (z.sends ⟨w,d,l⟩) := by
  have j : z.sends ⟨w,d,l⟩ ↔ z.src=w ∧
      ∃ i ∈ z.list, i.joint=true ∧ i.dest=d ∧ i.edge=l := by
    constructor
    · rintro ⟨i,h,e⟩
      obtain ⟨u,v,y⟩ := Graph.Key.mk.inj e
      exact ⟨u,_,z.list.get_mem i,h,v,y⟩
    · rintro ⟨u,i,m,k,v,y⟩
      obtain ⟨a,rfl⟩ := List.mem_iff_get.mp m
      exact ⟨a,k,(Graph.Key.mk.injEq ..).to_iff.mpr ⟨u,v,y⟩⟩
  rw [j]
  apply (sameColour (source h) k).and
  apply some_ok (arrows h)
  intro i _
  exact (isTrue rfl).and ((sameColour rfl (out v)).and (equal_as Code.edge_inj rfl (out g)))

def requestCount (z d : Prog) :=
  count z.right (bothTrue (negate current.right.right) (colourEq current.left (outer d)))

theorem request_eval (h : p.run x=Code.star Code.tint z) (k : q.run x=Code.tint d) :
    (requestCount p q).run x=.num (z.requests d).length := by
  let P (j : Arrow (Class D n) Edge) := ¬j.joint=true ∧ j.dest=d
  have e : (z.requests d).length=takeCount z.list P := by
    have w : ∀ k, k ≤ (z.requests d).length ↔ k ≤ takeCount z.list P := by
      intro k
      rw [← index_count]
      exact (show Lists (z.requests d) (fun i => P (z.list.get i)) from
        ⟨nodup_filter _ (range_nodup _),z.member d⟩).count k |>.symm
    exact Nat.le_antisymm ((w _).mp (Nat.le_refl _)) ((w _).mpr (Nat.le_refl _))
  rw [e]
  exact counted (arrows h) (fun j _ => (isTrue rfl).not.and (sameColour rfl (out k)))

def unequal (z j : Prog) :=
  implies (eitherTrue (single j.left) j.right.right) (negate (colourEq j.left z.left))
def separate (i j u v : Prog) :=
  implies (colourEq i.left j.left)
    (implies (eitherTrue (single i.left) (bothTrue i.right.right j.right.right)) (eq u v))
def valid (m z : Prog) :=
  bothTrue (leq (op .length z.right) m) (bothTrue (allIn z.right (unequal (outer z) current))
    (allPos z.right (allPos (outer z).right
      (separate (outer (atPos z.right)) (atPos (outer z).right)
        (outer current) current))))

theorem valid_eval (h : p.run x=Code.star Code.tint z) (k : q.run x=.num n) :
    Yes (valid q p) x (z.Valid Class.one n) := by
  have e : z.Valid Class.one n ↔ z.list.length ≤ n ∧
      (∀ i, Class.one (z.dest i) ∨ z.shared i → z.dest i≠z.src) ∧
      (∀ i j, z.dest i=z.dest j → Class.one (z.dest i) ∨ z.shared i ∧ z.shared j → i=j) :=
    ⟨fun a => ⟨a.length,a.unequal,a.separate⟩,fun a => ⟨a.1,a.2.1,a.2.2⟩⟩
  rw [e]
  apply (le (sizeOf (arrows h)) k).and
  apply Yes.and
  · apply all_items (P:=fun i => Class.one i.dest ∨ i.joint=true → i.dest≠z.src) h
    intro i _
    have a : current.run (.pair x (Code.arrow Code.tint i))=Code.arrow Code.tint i := rfl
    exact ((single_eval (dest a)).or (joint a)).imp ((sameColour (dest a) (out (source h))).not)
  apply all_pos (arrows h)
  intro i
  apply all_pos (arrows (out h))
  intro j
  have a := at_eval (arrows h) i
  have b := at_eval (arrows (out (u:=Enc.fin i) h)) j
  exact (sameColour (out (dest a)) (dest b)).imp
    (((single_eval (out (dest a))).or ((joint a).outer _ |>.and (joint b))).imp
      (equal_as Enc.fin_inj rfl rfl))

end ModalDL.Verifier
