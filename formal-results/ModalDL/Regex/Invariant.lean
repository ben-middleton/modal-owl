import ModalDL.Regex.Graph

/-! Backward invariants give the converse even when an epsilon path
can loop indefinitely. An accepting run is always finite. -/
namespace ModalDL.Regex
open Roles Time
variable {A : Type}

def Holds (I : D → Lang A) (e : Arc D A) :=
  ∀ w, I e.dst w → I e.src (NFA.spell e.sym w)

def closed (g : Graph A) (I : D → Lang A) := ∀ e ∈ g, Holds I e

theorem closed_append (p q : Graph A) (I : D → Lang A) :
    closed (p++q) I ↔ closed p I ∧ closed q I := by simp only [closed,List.forall_mem_append]

def combine (a b : Lang A) (l r : D → Lang A) : D → Lang A
  | .num 0 => a
  | .num _ => b
  | .pair (.num 0) q => l q
  | .pair _ q => r q

@[simp] theorem left_col (a b : Lang A) (l r : D → Lang A) (q) :
    combine a b l r (L q) = l q := rfl
@[simp] theorem right_col (a b : Lang A) (l r : D → Lang A) (q) :
    combine a b l r (R q) = r q := rfl
@[simp] theorem start_col (a b : Lang A) (l r : D → Lang A) :
    combine a b l r start = a := rfl
@[simp] theorem stop_col (a b : Lang A) (l r : D → Lang A) :
    combine a b l r stop = b := rfl

theorem closed_left {g : Graph A} {l} (h : closed g l) (a b r) :
    closed (g.map (rename L)) (combine a b l r) := by
  rw [closed,List.forall_mem_map]
  exact h

theorem closed_right {g : Graph A} {r} (h : closed g r) (a b l) :
    closed (g.map (rename R)) (combine a b l r) := by
  rw [closed,List.forall_mem_map]
  exact h

theorem E.invariant (x : E A) (z : Lang A) :
    ∃ I, closed x.graph I ∧ I start = dot x.accepts z ∧ I stop = z := by
  induction x generalizing z with
  | empty =>
    exact ⟨combine (dot _ z) z (fun _ => z) (fun _ => z),by simp [closed,graph],rfl,rfl⟩
  | eps =>
    refine ⟨combine (dot _ z) z (fun _ => z) (fun _ => z),?_,rfl,rfl⟩
    rw [graph,closed,List.forall_mem_singleton]
    exact fun w h => ⟨[],w,rfl,rfl,h⟩
  | lit a =>
    refine ⟨combine (dot _ z) z (fun _ => z) (fun _ => z),?_,rfl,rfl⟩
    rw [graph,closed,List.forall_mem_singleton]
    exact fun w h => ⟨[a],w,rfl,rfl,h⟩
  | alt x y ih jh =>
    obtain ⟨l,hl,ls,le⟩ := ih z
    obtain ⟨r,hr,rs,re⟩ := jh z
    refine ⟨combine (dot _ z) z l r,?_,rfl,rfl⟩
    rw [graph,closed_append,closed_append]
    refine ⟨?_,closed_left hl _ _ _,closed_right hr _ _ _⟩
    simp only [closed,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,
      Holds,wire,NFA.spell,start_col,stop_col,left_col,right_col,ls,rs,le,re]
    exact ⟨fun w ⟨u,v,e,g,h⟩ => ⟨u,v,e,Or.inl g,h⟩,
      fun w ⟨u,v,e,g,h⟩ => ⟨u,v,e,Or.inr g,h⟩,fun _ => id,fun _ => id⟩
  | seq x y ih jh =>
    obtain ⟨l,hl,ls,le⟩ := ih (dot y.accepts z)
    obtain ⟨r,hr,rs,re⟩ := jh z
    refine ⟨combine (dot _ z) z l r,?_,rfl,rfl⟩
    rw [graph,closed_append,closed_append]
    refine ⟨?_,closed_left hl _ _ _,closed_right hr _ _ _⟩
    simp only [closed,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,
      Holds,wire,NFA.spell,start_col,stop_col,left_col,right_col,ls,rs,le,re,accepts,dot_assoc]
    exact ⟨fun _ => id,fun _ => id,fun _ => id⟩
  | star x ih =>
    obtain ⟨l,hl,ls,le⟩ := ih (dot (Many x.accepts) z)
    refine ⟨combine (dot _ z) z l l,?_,rfl,rfl⟩
    rw [graph,closed_append]
    refine ⟨?_,closed_left hl _ _ _⟩
    simp only [closed,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,
      Holds,wire,NFA.spell,start_col,stop_col,left_col,ls,le,accepts]
    exact ⟨fun w h => ⟨[],w,rfl,.nil,h⟩,
      fun _ ⟨a,_,e,g,⟨b,c,f,p,q⟩⟩ => ⟨_,c,by rw [e,f,List.append_assoc],.add g p,q⟩,fun _ => id⟩

theorem E.machine_correct (x : E A) (w) : x.machine.accepts w ↔ x.accepts w := by
  refine ⟨?_,fun h => (x.path h).accepts⟩
  obtain ⟨I,g,s,t⟩ := x.invariant (fun v => v = [])
  have ok {p v} (a : NFA.Run x.machine p v) : I p v := by
    induction a with
    | @done q e =>
      have : q = stop := List.mem_singleton.mp e
      rw [this,t]
    | move e _ ih => exact g _ e _ ih
  intro h
  have v : I start w := ok h
  rw [s] at v
  obtain ⟨a,v,rfl,k,rfl⟩ := v
  simpa using k

end ModalDL.Regex
