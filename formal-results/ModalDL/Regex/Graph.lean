import ModalDL.Regex.Language
import ModalDL.Time.Data

/-! Thompson graphs with explicit epsilon connectors. Interior states
of the two children carry distinct tags. Entry and exit are shared
by convention, with the convention reinstated at each parent. -/
namespace ModalDL.Regex
open DL Roles Time
variable {A : Type}

abbrev Graph (A : Type) := List (Arc D A)

def start := D.num 0
def stop := D.num 1
def L (q : D) := D.tag 0 q
def R (q : D) := D.tag 1 q
def wire (p q : D) : Arc D A := ⟨p,none,q⟩
def rename (f : D → D) (e : Arc D A) : Arc D A := ⟨f e.src,e.sym,f e.dst⟩

def E.graph : E A → Graph A
  | .empty => []
  | .eps => [wire start stop]
  | .lit a => [⟨start,some a,stop⟩]
  | .alt x y =>
      [wire start (L start),wire start (R start),wire (L stop) stop,wire (R stop) stop] ++
        (x.graph.map (rename L) ++ y.graph.map (rename R))
  | .seq x y =>
      [wire start (L start),wire (L stop) (R start),wire (R stop) stop] ++
        (x.graph.map (rename L) ++ y.graph.map (rename R))
  | .star x =>
      [wire start stop,wire start (L start),wire (L stop) start] ++ x.graph.map (rename L)

def E.machine (x : E A) : NFA A := ⟨D,start,[stop],x.graph⟩

theorem E.graph_bound (x : E A) : x.graph.length ≤ 4*x.size := by
  induction x <;> simp only [graph,List.length_cons,List.length_nil,List.length_append,
    List.length_map,size] <;> omega

theorem E.machine_bound (x : E A) : x.machine.size ≤ 14*x.size := by
  have := x.graph_bound
  have := x.pos
  simp only [machine,NFA.size,List.length_cons,List.length_nil]
  omega

inductive Path (g : Graph A) : D → List A → D → Prop
  | here (p) : Path g p [] p
  | step {p a q w r} : (⟨p,a,q⟩ : Arc D A) ∈ g →
      Path g q w r → Path g p (NFA.spell a w) r

namespace Path
variable {g k : Graph A} {p q r : D} {u v : List A}

theorem concat (a : Path g p u q) (b : Path g q v r) : Path g p (u++v) r := by
  induction a with
  | here => exact b
  | @step _ a _ _ _ e _ ih =>
    cases a <;> exact .step e (ih b)

theorem via (e : wire p q ∈ g) (a : Path g q u r) : Path g p u r :=
  .step (a:=none) e a

theorem bridge (a : Path g p u q) (e : wire q r ∈ g) : Path g p u r := by
  simpa using a.concat (via e (.here _))

theorem within (f : D → D) (h : ∀ e ∈ g, rename f e ∈ k)
    (a : Path g p u q) : Path k (f p) u (f q) := by
  induction a with
  | here => exact .here _
  | step e _ ih => exact .step (h _ e) ih

theorem accepts {x : E A} (a : Path x.graph start u stop) : x.machine.accepts u := by
  have lift (p q w) (g : Path x.graph p w q)
      (endpt : q = stop) : NFA.Run x.machine p w := by
    induction g with
    | here => exact .done (List.mem_singleton.mpr endpt)
    | step e _ ih => exact .move e (ih endpt)
  exact lift _ _ _ a rfl

end Path

theorem E.path (x : E A) {w} (h : x.accepts w) : Path x.graph start w stop := by
  induction x generalizing w with
  | empty => contradiction
  | eps =>
    have : w = [] := h
    subst w
    exact Path.via (by simp [graph]) (.here _)
  | lit a =>
    have : w = [a] := h
    subst w
    exact .step (a:=some a) (q:=stop) (by simp [graph]) (.here stop)
  | alt x y ih jh =>
    rw [accepts] at h
    rcases h with g|g
    · refine Path.via (q:=L start) (by simp [graph]) (Path.bridge (q:=L stop) ?_ (by simp [graph]))
      exact Path.within L (fun _ e => List.mem_append_right _
        (List.mem_append_left _ (List.mem_map_of_mem e))) (ih g)
    · refine Path.via (q:=R start) (by simp [graph]) (Path.bridge (q:=R stop) ?_ (by simp [graph]))
      exact Path.within R (fun _ e => List.mem_append_right _
        (List.mem_append_right _ (List.mem_map_of_mem e))) (jh g)
  | seq x y ih jh =>
    obtain ⟨u,v,rfl,a,b⟩ := h
    refine Path.via (q:=L start) (by simp [graph]) (Path.concat (q:=L stop) ?_ ?_)
    · exact Path.within L (fun _ e => List.mem_append_right _
        (List.mem_append_left _ (List.mem_map_of_mem e))) (ih a)
    · refine Path.via (q:=R start) (by simp [graph]) (Path.bridge (q:=R stop) ?_ (by simp [graph]))
      exact Path.within R (fun _ e => List.mem_append_right _
        (List.mem_append_right _ (List.mem_map_of_mem e))) (jh b)
  | star x ih =>
    rw [accepts] at h
    induction h with
    | nil => exact Path.via (by simp [graph]) (.here _)
    | add e _ k =>
      refine Path.via (q:=L start) (by simp [graph]) (Path.concat (q:=L stop) ?_
        (Path.via (by simp [graph]) k))
      exact Path.within L (fun _ h => List.mem_append_right _ (List.mem_map_of_mem h)) (ih e)

end ModalDL.Regex
