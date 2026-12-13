import ModalDL.Verifier.Star

namespace ModalDL.Verifier
open DL Time Prog Certificate Graph Balance
variable {n : Nat} {x : D} {p q r c : Prog} {z : Star (Class D n) Edge}
  {d : Class D n} {i : Arrow (Class D n) Edge} {t : Code.Sheet n}

def totalColour (t c : Prog) := value t (colourEq current.left.left (outer c))

theorem totalColour_eval (h : p.run x=.seq Code.entry t) (k : q.run x=Code.tint d) :
    (totalColour p q).run x=Code.size (Sheet.value (fun a => a.src=d) t) :=
  value_eval h (fun _ _ => sameColour rfl (out k))

def unclaimed (t c d : Prog) :=
  value t (bothTrue (colourEq current.left.left (outer d)) (negate (asks current.left (outer c))))
def supply (t z i : Prog) :=
  implies (single z.left) (amount (unclaimed t z.left i.left) (requestCount z i.left))

theorem supply_eval (h : p.run x=.seq Code.entry t) (k : q.run x=Code.star Code.tint z)
    (e : r.run x=Code.arrow Code.tint i) :
    Yes (supply p q r) x (Class.one z.src →
      (Sheet.value (fun a => a.src=i.dest ∧ ¬a.asks z.src) t).has (z.requests i.dest).length) := by
  apply (single_eval (source k)).imp
  apply amount_eval _ (request_eval k (dest e))
  exact value_eval h (fun j _ => (sameColour rfl (out (dest e))).and
    (asks_eval (z:=j.1) rfl (out (source k))).not)

def tally (t c d e : Prog) := value t (sends current.left (outer c) (outer d) (outer e))

theorem tally_eval {a : Class D n} {e : Edge}
    (h : p.run x=.seq Code.entry t) (k : q.run x=Code.tint a)
    (g : r.run x=Code.tint d) (v : c.run x=Code.edge e) :
    (tally p q r c).run x=Code.size (Sheet.value (fun z => z.sends ⟨a,d,e⟩) t) :=
  value_eval h (fun j _ => sends_eval (z:=j.1) rfl (out k) (out g) (out v))

def balance (t z i : Prog) :=
  let e := i.right.left
  implies i.right.right (eq (tally t z.left i.left e) (tally t i.left z.left (flip e)))

theorem balance_eval (h : p.run x=.seq Code.entry t) (k : q.run x=Code.star Code.tint z)
    (e : r.run x=Code.arrow Code.tint i) :
    Yes (balance p q r) x (i.joint=true →
      let a : Graph.Key _ _ := ⟨z.src,i.dest,i.edge⟩
      Sheet.value (fun u => u.sends a) t=Sheet.value (fun u => u.sends (a.rev revEdge)) t) :=
  (joint e).imp (equal_as Code.size_inj
    (tally_eval h (source k) (dest e) (edge e))
    (tally_eval (e:=marked i.edge) h (dest e) (source k) (flip_eval (l:=i.edge) (edge e))))

def entryTests (n t z : Prog) :=
  let count := totalColour t z.left
  let quota := bin .add (bin .mul (num 6) n) yes
  bothTrue (valid n z) <| bothTrue (implies (single z.left) (eq count yes)) <|
  bothTrue (implies (negate (single z.left)) (amount count quota)) <|
  bothTrue (allIn z.right (amount (totalColour (outer t) current.left) yes)) <|
  bothTrue (allIn z.right (supply (outer t) (outer z) current))
    (allIn z.right (balance (outer t) (outer z) current))

def requirements (t : Code.Sheet n) (z : Star (Class D n) Edge) :=
  z.Valid Class.one n ∧
    (Class.one z.src → Sheet.value (fun a => a.src=z.src) t = .few 1) ∧
    (¬Class.one z.src → (Sheet.value (fun a => a.src=z.src) t).has (quota n)) ∧
    (∀ i, (Sheet.value (fun a => a.src=z.dest i) t).has 1) ∧
    (∀ i, Class.one z.src →
      (Sheet.value (fun a => a.src=z.dest i ∧ ¬a.asks z.src) t).has (z.requests (z.dest i)).length) ∧
    (∀ i, z.shared i →
      Sheet.value (fun a => a.sends (z.key i)) t=Sheet.value (fun a => a.sends ((z.key i).rev revEdge)) t)

theorem entryTests_eval (a : c.run x=.num n) (h : p.run x=.seq Code.entry t)
    (k : q.run x=Code.star Code.tint z) :
    Yes (entryTests c p q) x (requirements t z) := by
  have g := totalColour_eval h (source k)
  have w : (bin .add (bin .mul (num 6) c) yes).run x=.num (quota n) := by
    simp [Time.Op.run,a,yes,quota]
  apply (valid_eval k a).and
  apply ((single_eval (source k)).imp (equal_as Code.size_inj g rfl)).and
  apply ((single_eval (source k)).not.imp (amount_eval g w)).and
  apply Yes.and
  · exact all_items (q:=amount (totalColour (outer p) current.left) yes) (P:=fun i => (Sheet.value (fun a => a.src=i.dest) t).has 1) k
      (fun i _ => amount_eval (totalColour_eval (out h) rfl) rfl)
  apply Yes.and
  · exact all_items (q:=supply (outer p) (outer q) current) (P:=fun i => Class.one z.src →
      (Sheet.value (fun a => a.src=i.dest ∧ ¬a.asks z.src) t).has (z.requests i.dest).length)
      k (fun i _ => supply_eval (i:=i) (out h) (out k) rfl)
  · exact all_items (q:=balance (outer p) (outer q) current) (P:=fun i => i.joint=true →
      let a : Graph.Key _ _ := ⟨z.src,i.dest,i.edge⟩
      Sheet.value (fun u => u.sends a) t=Sheet.value (fun u => u.sends (a.rev revEdge)) t)
      k (fun i _ => balance_eval (i:=i) (out h) (out k) rfl)

def ledger (n t : Prog) := allIn t (entryTests (outer n) (outer t) current.left)

theorem ledger_eval (a : c.run x=.num n) (h : p.run x=.seq Code.entry t) :
    Yes (ledger c p) x (Checked t Class.one n revEdge) := by
  refine (all_ok (P:=fun e => requirements t e.1) h
    (fun e _ => entryTests_eval (out a) (out h) rfl)).congr ?_
  constructor
  · intro g
    exact ⟨fun z k => (g z k).1,fun z k => (g z k).2.1,fun z k => (g z k).2.2.1,
      fun z k => (g z k).2.2.2.1,fun z k => (g z k).2.2.2.2.1,fun z k => (g z k).2.2.2.2.2⟩
  · exact fun g z k => ⟨g.valid z k,g.single z k,g.many z k,g.occurs z k,g.supply z k,g.balances z k⟩

end ModalDL.Verifier
