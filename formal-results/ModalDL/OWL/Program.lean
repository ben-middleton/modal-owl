import ModalDL.OWL.Inclusions

namespace ModalDL.OWL.Builder
open DL Time Time.Prog Time.Compiler
variable {s : Sig}

def normalize :=
  let laws := copy.left.right.left
  let facts := copy.left.right.right
  let emit (f : Prog) := after f (both current.outer current)
  both copy.left.left (assemble
    (bind laws (after roles current)) (bind laws (after datas current))
    (append (define current) (bind laws (emit inclusions)))
    (bind laws (emit keys)) (map facts (emit here)) (num 0))

theorem normalize_eval (o : Document s) (t : Table s) :
    normalize.run (.pair (Code.document o) (.seq Code.concept t)) =
      Enc.input (o.normalize t).input := by
  let x := D.pair (Code.document o) (.seq Code.concept t)
  have ls : copy.left.right.left.run x = D.seq Code.law o.laws := rfl
  have fs : copy.left.right.right.run x = D.seq Code.fact o.facts := rfl
  have tab : current.run x = D.seq Code.concept t := rfl
  unfold normalize assemble
  exact pair_congr rfl (pair_congr
    (bind_to ls (fun l _ => roles_eval l)) (pair_congr
    (bind_to ls (fun l _ => datas_eval l)) (pair_congr
    (app_eval (define_eval tab) (bind_to ls (fun l _ => inclusions_eval t l))) (pair_congr
    (bind_to ls (fun l _ => keys_eval t l)) (pair_congr
    (map_to fs (fun a _ => here_eval t a)) rfl)))))

def extra (p : Prog) : Kind → Prog
  | .consistency => num 0
  | .satisfiability => array [p]
  | .instanceOf => array [p.right]
  | .subclass => array [p.left,p.right]

theorem extra_eval (q : Ask s) {p : Prog} {x} (g : p.run x = Code.question q) :
    (extra p q.kind).run x = D.seq Code.concept q.operands := by
  cases q <;> simp [Ask.kind,extra,g] <;> rfl

def query (tab p : Prog) : Kind → Prog
  | .consistency => num 0
  | .satisfiability => reference tab p
  | .instanceOf => both p.left (reference tab p.right)
  | .subclass => both (reference tab p.left) (reference tab p.right)

theorem query_eval (q : Ask s) (t : Table s) {tab p : Prog} {x}
    (a : tab.run x = .seq Code.concept t) (g : p.run x = Code.question q) :
    (query tab p q.kind).run x = (q.translate t).code := by
  cases q with
  | consistency => rfl
  | satisfiability c => exact reference_eval a g
  | instanceOf i c =>
    rw [Ask.kind,query,run_both,run_left,g]
    exact pair_congr rfl (reference_eval a (by rw [run_right,g]; rfl))
  | subclass c e =>
    rw [Ask.kind,query,run_both]
    exact pair_congr (reference_eval a (by rw [run_left,g]; rfl))
      (reference_eval a (by rw [run_right,g]; rfl))

def retain (l : Level) (x b : Prog) := match l with
  | .single => both x b
  | .double => x

def readDoc (l : Level) (x : Prog) := match l with
  | .single => x.left
  | .double => x

def decide (l : Level) (k : Kind) :=
  let source := copy.right.left
  let doc := readDoc l source
  let arg := copy.right.right
  let rows := makePool (append (roots doc) (extra arg k))
  let norm := after normalize (both doc.outer current)
  save rows (both copy.left.outer
    (both (retain l norm source.right.outer) (query current arg.outer k)))

def matrix (l : Level) :=
  let source := copy.left.right
  let doc := readDoc l source
  let norm := after normalize (both doc (makePool (roots doc)))
  both (both copy.left.left (retain l norm source.right)) (map copy.right (even current))

end ModalDL.OWL.Builder
