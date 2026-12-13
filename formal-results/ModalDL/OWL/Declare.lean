import ModalDL.OWL.Classes

/-! Convert a selected list of class identifiers, including unused
ones, to an ontology whose logical axioms mention them all. -/
namespace ModalDL.OWL.AllClasses
open DL Time Prog Compiler

def mention {s : Sig} (i : Nat) : Law s := .sub (.atom i) (.atom i)

variable (h : Vocabulary)
def declare : InputFile :=
  {h.toInputFile with document :=
    {h.document with laws := h.names.map mention ++ h.document.laws}}

theorem mentions {i} (a : i ∈ h.names) : i ∈ (all (declare h)).names := by
  apply (covers _ _).mpr
  refine .inr (root_mem ?_)
  exact List.mem_append_left _ (List.mem_flatMap.mpr
    ⟨mention i,List.mem_append_left _ (List.mem_map_of_mem a),List.mem_cons_self ..⟩)

theorem same (d : Directory) (f) :
    (declare h).document.models d f ↔ h.document.models d f := by
  constructor
  · exact fun g => ⟨fun w l t => g.1 w l (List.mem_append_right _ t),g.2⟩
  · intro g
    refine ⟨?_,g.2⟩
    intro w l t
    rcases List.mem_append.mp t with a|a
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp a
      exact fun _ => id
    · exact g.1 w l a

theorem consistency (d : Directories) :
    (declare h).consistent d ↔ h.consistent d := exists_congr (same h _)

theorem roles : (declare h).document.laws.flatMap Law.roles =
    h.document.laws.flatMap Law.roles := by
  simp [declare,mention,Law.roles]

theorem allowed {l} (g : h.legal l) : (all (declare h)).legal l := by
  obtain ⟨⟨S,u⟩,b⟩ := g
  refine ⟨⟨S,?_,?_,?_⟩,?_⟩
  · change Roles.Base ((declare h).document.laws.flatMap Law.roles) S
    rw [roles]
    exact u.toBase
  · intro t ht
    rcases List.mem_append.mp ht with a|a
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp a
      trivial
    · exact u.roles t a
  · intro c hc
    simp only [all,declare,pool,Document.roots,List.flatMap_append,List.mem_append,
      List.flatMap_map,List.mem_flatMap,Function.comp_apply] at hc
    have e := u.terms c
    simp only [pool,Document.roots,List.flatMap_append,List.mem_append,
      List.mem_flatMap] at e
    rcases hc with (⟨b,⟨i,_,hb⟩,g⟩|t)|t
    · simp [mention,Law.roots] at hb
      subst b
      simp [Concept.parts] at g
      subst c
      trivial
    · exact e (.inl t)
    · exact e (.inr t)
  · change (declare h).supplied l
    unfold InputFile.supplied
    rw [roles]
    exact b

def includeNames (doc ns : Prog) :=
  let c := leaf 1 current
  let laws := append (map ns (both (tag 0) (array [c,c]))) doc.right.left
  both doc.left (both laws doc.right.right)

def expand (l : Level) :=
  let f := copy.left.right
  let t := includeNames (Builder.readDoc l f) copy.right
  both copy.left.left (Builder.retain l t f.right)

theorem expand_eval {l} (g : h.legal l) :
    (expand l).run h.code = input (declare h) := by
  let doc := Builder.readDoc l copy.left.right
  have e : doc.run h.code = Code.document h.document := h.read_correct g.2 rfl
  apply pair_congr rfl
  refine h.retain_correct g.2 (y:=Code.document (declare h).document) ?_ rfl
  unfold includeNames
  refine pair_congr ?_ (pair_congr (app_eval ?_ ?_) ?_)
  · rw [run_left,e]; rfl
  · exact map_to (a:=D.num) rfl (fun _ _ => rfl)
  · rw [run_left,run_right,e]; rfl
  · rw [run_right,run_right,e]; rfl

end ModalDL.OWL.AllClasses
