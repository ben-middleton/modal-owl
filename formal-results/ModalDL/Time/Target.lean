import ModalDL.Time.Compile

namespace ModalDL.Time.Enc
open DL Target Address D
variable {s : Sig} {m n : Nat}

def column : Column n m → D
  | .point => tag 0
  | .goal => tag 1
  | .subject i => tag 2 (fin i)
  | .request i => tag 3 (fin i)
  | .bit i => tag 4 (fin i)

def guard (g : Guard s) : D := pair (fin g.left) (pair (fin g.right) (prop g.prop))

def atom : Atom s m → D
  | .old i => tag 0 (num i)
  | .label i => tag 1 (fin i)
  | .centre => tag 2
  | .digit i => tag 3 (column i)
  | .flag g => tag 4 (guard g)

def letter : Letter s m → D
  | .old r => tag 0 (fin r)
  | .zone => tag 1
  | .home => tag 2
  | .spoke i => tag 3 (person i)
  | .step i => tag 4 (column i)
  | .witness i => tag 5 (fin i)

def op : Target.Op s m → D
  | .fwd r => tag 0 (letter r)
  | .rev r => tag 1 (letter r)
  | .top => tag 2
  | .bot => tag 3

def field : Data s → D
  | none => num 0
  | some (.old p) => tag 0 (fin p)
  | some (.stored a p) => tag 1 (pair (fin a) (fin p))
  | some (.copy g a p) => tag 2 (pair (guard g) (pair (fin a) (fin p)))
  | some (.pool a u) => tag 3 (pair (fin a) (test u))
  | some (.part g a u) => tag 4 (pair (guard g) (pair (fin a) (test u)))

def concept : C s m → D
  | .top => leaf 0
  | .bot => leaf 12
  | .anchor => leaf 13
  | .atom a => leaf 1 (atom a)
  | .neg a => unary 4 (num 0) (concept a)
  | .both a b => node (tag 5) (concept a) (concept b)
  | .either a b => node (tag 14) (concept a) (concept b)
  | .some r c => unary 6 (op r) (concept c)
  | .only r c => unary 15 (op r) (concept c)
  | .ge k r c => unary 7 (pair (num k) (op r)) (concept c)
  | .self r => leaf 8 (op r)
  | .data k p t => leaf 9 (pair (field p) (pair (num t) (num k)))

def ax : Ax s m → D
  | .sub a b => tag 0 (pair (concept a) (concept b))
  | .nonempty a => tag 1 (concept a)
  | .incl w r => tag 2 (pair (seq op w) (op r))
  | .apart r u => tag 3 (pair (op r) (op u))
  | .func r => tag 4 (op r)
  | .dsub p q => tag 5 (pair (field p) (field q))
  | .dapart p q => tag 6 (pair (field p) (field q))
  | .drange p t => tag 7 (pair (field p) (num t))

def theory (l : Theory s m) := pair (sig s) (pair (directory m) (seq ax l))

theorem every (cs : List (C s m)) :
    (D.chain (D.tag 5) (leaf 0) (cs.map concept)) = concept (.every cs) := by
  induction cs <;> simp only [C.every,concept,List.map_cons,List.map_nil,chain, *]

theorem any (cs : List (C s m)) :
    (D.chain (D.tag 14) (leaf 12) (cs.map concept)) = concept (.any cs) := by
  induction cs <;> simp only [C.any,concept,List.map_cons,List.map_nil,chain, *]

end ModalDL.Time.Enc
