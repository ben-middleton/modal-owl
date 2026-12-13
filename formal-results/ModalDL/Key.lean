import ModalDL.Cut

/-! A key compares two rigid objects in a single slice. Its ordinary
translation can choose any data property on which the two have no common
value. An empty list of choices forces the two objects to coincide. -/
namespace ModalDL.Target
open DL
variable {s : Sig} {m : Nat} {d : DataMap}

def via (a : Fin s.names) (c : C s m) : C s m := .some (.fwd (.spoke (.inl a))) c
def shared (a b : Fin s.names) (r : Role s) : C s m :=
  .any ((List.finRange s.names).map fun z =>
    .both (via a (.some (relabel r) (tag (.inl z)))) (via b (.some (relabel r) (tag (.inl z)))))

def keyRule (k : Key s (Plain s m)) (a b : Fin s.names) : Ax s m :=
  .sub (.both centre (.both (via a (translate k.cls)) (.both (via b (translate k.cls))
    (.every (k.obj.map (shared a b))))))
    (.either (via a (tag (.inl b))) (.any (k.dat.map fun p => enabled ⟨a,b,p⟩)))

def keyRules (t : Flat s m) : Theory s m :=
  t.task.keys.flatMap fun k => (List.finRange s.names).flatMap fun a =>
    (List.finRange s.names).map (keyRule k a)

def KeyCheck (l : Model s m d) (w : Center l) (u : Marked s d m)
    (k : Key s (Plain s m)) (a b : Fin s.names) :=
  plain u k.cls (u.loc.rigid a) → plain u k.cls (u.loc.rigid b) →
  (∀ r ∈ k.obj, ∃ z, u.loc.rel r (u.loc.rigid a) (u.loc.rigid z) ∧
    u.loc.rel r (u.loc.rigid b) (u.loc.rigid z)) →
  u.loc.rigid a = u.loc.rigid b ∨ ∃ p ∈ k.dat, l.unary (.flag ⟨a,b,p⟩) w.val

def KeyAt (l : Model s m d) (w : Center l) (k : Key s (Plain s m)) (a b : Fin s.names) :=
  l.atC (via a (translate k.cls)) w.val → l.atC (via b (translate k.cls)) w.val →
    l.atC (.every (k.obj.map (shared a b))) w.val →
    l.atC (.either (via a (tag (.inl b))) (.any (k.dat.map fun p => enabled ⟨a,b,p⟩))) w.val

theorem keys_iff (l : Model s m d) (t : Flat s m) :
    l.sat (keyRules t) ↔ ∀ k ∈ t.task.keys, ∀ a b w, KeyAt l w k a b := by
  simp only [keyRules,sat_for,sat_map,fin_mem,forall_const,keyRule,Model.holds]
  constructor
  · exact fun f k hk a b w u v p => f k hk a b w.val ⟨w.property,u,v,p⟩
  · exact fun f k hk a b x z => f k hk a b ⟨x,z.1⟩ z.2.1 z.2.2.1 z.2.2.2

variable {t : Flat s m} {l : Model s m d} {w : Center l} {u : Marked s d m}

namespace Slice
variable (e : Slice t l w u) (h : Layout l)
include e h

theorem via_iff (a : Fin s.names) (c : C s m) :
    l.atC (via a c) w.val ↔ l.atC c (e.put (u.loc.rigid a)) :=
  e.spoke_iff h _ _

theorem named_edge (a z : Fin s.names) (r : Role s) :
    l.atC (via a (.some (relabel r) (tag (.inl z)))) w.val ↔
      u.loc.rel r (u.loc.rigid a) (u.loc.rigid z) := by
  rw [e.via_iff h,e.ex_iff h]
  simp only [e.name_iff h,exists_eq_right,Local.rigid]

theorem shared_iff (a b : Fin s.names) (r : Role s) :
    l.atC (shared a b r) w.val ↔
      ∃ z, u.loc.rel r (u.loc.rigid a) (u.loc.rigid z) ∧
        u.loc.rel r (u.loc.rigid b) (u.loc.rigid z) := by
  rw [shared,any_map]
  simp only [fin_mem,true_and,Model.atC,e.named_edge h]

theorem key (k) (hk : k ∈ t.task.keys) (a b : Fin s.names) :
    KeyAt l w k a b ↔ KeyCheck l w u k a b := by
  have hc : Covered t k.cls := cover_root (List.mem_append_right _ (List.mem_map_of_mem hk))
  unfold KeyAt KeyCheck
  rw [e.via_iff h,e.formula h _ hc,e.via_iff h,e.formula h _ hc,every_map]
  simp only [e.shared_iff h,Model.atC,e.via_iff h,e.name_iff h,any_map,enabled,Local.rigid]

end Slice

theorem Cut.keys (h : Layout l) (ok : DataOK t l) (ks : l.sat (keyRules t))
    (w : Center l) (k) (hk : k ∈ t.task.keys) :
    k.holds (take h w).loc (plain (take h w)) := by
  intro i j hi hj obj dat
  obtain ⟨a,ea,ra⟩ := rigid_row h w i
  obtain ⟨b,eb,rb⟩ := rigid_row h w j
  let u := take h w
  have aa : u.loc.rigid a = u.loc.rigid i := ea
  have bb : u.loc.rigid b = u.loc.rigid j := eb
  have chk := ((slice h ok w).key h k hk a b).mp ((keys_iff ..).mp ks k hk a b w)
  unfold KeyCheck at chk
  rw [aa,bb] at chk
  rcases chk hi hj obj with eq | ⟨p,hp,flag⟩
  · exact eq
  · obtain ⟨v,vi,vj⟩ := dat p hp
    change row h w (name h w (.inl i)) p v at vi
    change row h w (name h w (.inl j)) p v at vj
    rw [ra] at vi
    rw [rb] at vj
    exact False.elim (ok.separate ⟨a,b,p⟩ w.val flag v vi vj)

end ModalDL.Target
