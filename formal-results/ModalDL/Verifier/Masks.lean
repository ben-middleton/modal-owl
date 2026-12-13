import ModalDL.Verifier.Trace

/-! These programs enumerate the directories of mask positions. Their
polynomial output bounds will bound both label sizes and the exponents
in the number of distinct labels. -/
namespace ModalDL.Verifier
open DL Roles Target Time Prog Certificate
variable {s : Sig} {m : Nat} {t : Theory s m} {b : Bank (Node s m)}
  {x u : D} {p r : Prog} {a : Node s m}

def states (p r : Prog) :=
  let g := machine p r
  both g.left (append g.right.left (bind g.right.right (array [current.left,current.right.right])))

def marks (p : Prog) :=
  bind (symbols p) (bind (subs (outer p))
    (bind (array [no,yes]) (map (states (up p) role)
      (tag 2 (both (outer role) (both (outer cls) (both (outer current) current)))))))

def signList (p : Prog) := map (symbols p) (tag 1 current)
def keyList (p : Prog) := append (append (map (subs p) (tag 0 current)) (signList p)) (marks p)

theorem states_eval (h : p.run x=input t b u) (k : r.run x=Enc.orient a) :
    (states p r).run x = .seq id (stateNames b a) := by
  have w := machine_eval h k
  rw [stateNames,D.seq]
  apply Compiler.pair_congr (fst w)
  apply app_eval
  · rw [D.seq_id]; exact fst (snd w)
  exact bind_to (snd (snd w)) (fun i _ => rfl)

theorem signList_eval (h : p.run x=input t b u) :
    (signList p).run x = .seq key (signs s m) :=
  map_to (symbols_eval h) (fun _ _ => rfl)

theorem keyList_eval (h : p.run x=input t b u) :
    (keyList p).run x=.seq key (keys t b) := by
  refine app_eval (app_eval (map_to (subs_eval h) (fun _ _ => rfl)) (signList_eval h)) ?_
  apply bind_to (symbols_eval h)
  intro a _
  apply bind_to (out (subs_eval h))
  intro c _
  apply bind_to (a:=switch) (l:=[false,true]) rfl
  intro v _
  exact map_to (states_eval (a:=a) (out (out (out h))) rfl) (fun _ _ => rfl)

namespace Data
open Certificate.Values

def ranges (p : Prog) :=
  append (bind (axioms p) (tests current.left 7 (array [current.right.right]) no))
    (bind (subs p) (tests current.left.left 9 (array [current.left.right.right.left]) no))

def fields (p : Prog) :=
  let two := array [current.right.left,current.right.right]
  let one := array [current.right.left]
  append (bind (axioms p) (tests current.left 5 two <| tests current.left 6 two <|
      tests current.left 7 one no))
    (bind (subs p) (tests current.left.left 9 (array [current.left.right.left]) no))

theorem ranges_eval (h : p.run x=input t b u) :
    (ranges p).run x=.seq D.num (Values.ranges t) :=
  app_eval (bind_to (axioms_eval h) (fun a _ => by cases a <;> rfl))
    (bind_to (subs_eval h) (fun c _ => by cases c <;> rfl))

theorem fields_eval (h : p.run x=input t b u) :
    (fields p).run x=.seq Enc.field (Values.fields t) :=
  app_eval (bind_to (axioms_eval h) (fun a _ => by cases a <;> rfl))
    (bind_to (subs_eval h) (fun c _ => by cases c <;> rfl))

end Data
end ModalDL.Verifier
