import ModalDL.Time.Keys

namespace ModalDL.Time.Compiler
open DL Prog Build
variable {s : Sig} {m : Nat}

def subRules :=
  append (map (subs task) (sub (emit current.left) (emit current.right)))
    (map slots (sub (emit (body bodiesAt.outer current)) (bit current)))

theorem sub_eval (t : Flat s m) :
    subRules.run (Enc.flat t) = D.seq Enc.ax (Target.subRules t) := by
  unfold subRules Target.subRules
  refine app_eval (map_to (a:=Enc.pairOf Enc.plain) rfl ?_) (map_to (slots_eval t) ?_)
  · intro p _
    rw [sub,run_tag,run_both,emit_eval (a:=p.1) rfl,emit_eval (a:=p.2) rfl]
    rfl
  · intro i _
    rw [sub,run_tag,run_both,emit_eval (a:=t.body i) (body_eval t i rfl rfl)]
    rfl

def globalAt (a c : Prog) := sub (andC (named a) c) (onlyC (tag 2) (orC (neg (named a)) c))
def uniform :=
  bind names (append (map names.outer (globalAt current.outer (named current)))
    (map slots.outer (globalAt current.outer (bit current))))

theorem uniform_eval (t : Flat s m) :
    uniform.run (Enc.flat t) = D.seq Enc.ax (Target.uniform s m) := by
  unfold uniform Target.uniform
  refine bind_to (names_eval t) ?_
  intro a _
  exact app_eval (map_to (a:=Enc.fin) rfl (fun b _ => rfl))
    (map_to (a:=Enc.fin) (by rw [run_outer,slots_eval]) (fun i _ => rfl))

def demand :=
  let r := fwd (witness current)
  let step := sub (bit current) (someC r (emit (body bodiesAt.outer current)))
  append (append (array [step]) (bind names.outer (carry r.outer (named current))))
    (bind slots.outer (carry r.outer (bit current)))

def demands := bind slots demand

theorem demands_eval (t : Flat s m) :
    demands.run (Enc.flat t) = D.seq Enc.ax (Target.demands t) := by
  unfold demands Target.demands
  apply bind_to (slots_eval t)
  intro i _
  unfold demand Target.demand
  refine app_eval (app_eval ?_ (bind_to (a:=Enc.fin) rfl ?_)) (bind_to (a:=Enc.fin)
    (by rw [run_outer,slots_eval]) ?_)
  · rw [run_array_cons,sub,run_tag,run_both,someC,run_unary,
      emit_eval (a:=t.body i) (body_eval t i rfl rfl)]
    rfl
  · exact fun _ _ => carry_eval rfl rfl
  · exact fun _ _ => carry_eval rfl rfl

def wanted (cs : Prog) := nonempty (andC centre
  (every (map cs (someC (fwd zone) (emit current)))))

theorem wanted_eval {x} {p : Prog} {cs : List (Plain s m)}
    (g : p.run x = D.seq Enc.plain cs) : (wanted p).run x = Enc.ax (Target.wanted cs) := by
  have h : (every (map p (someC (fwd zone) (emit current)))).run x =
      Enc.concept (Target.C.every (cs.map fun c =>
        Target.C.some (.fwd .zone) (Target.translate c))) := by
    refine every_eval (map_to g ?_)
    intro c _
    rw [someC,run_unary,emit_eval (a:=c) rfl]; rfl
  rw [wanted,nonempty,run_tag,andC,run_node,h]
  rfl

def requirements := array [wanted (here task), wanted (there task),
  incl (array [rev zone]) (fwd zone)]

def pack :=
  let localRules := append (append (append layout dataRules) keyRules) (map (rs task) roleRule)
  let rest := append (append (append localRules subRules) uniform) demands
  both copy.left (both slots (append rest requirements))

theorem pack_eval (t : Flat s m) : pack.run (Enc.flat t) = Enc.theory (Target.pack t) := by
  unfold pack Enc.theory Target.pack
  refine pair_congr rfl (pair_congr (slots_eval t) ?_)
  refine app_eval (app_eval (app_eval (app_eval (app_eval (app_eval (app_eval (layout_eval t)
    (data_eval t)) (keys_eval t)) (map_to (a:=Enc.roleLaw) rfl (fun r _ => role_eval _ r)))
    (sub_eval t)) (uniform_eval t)) (demands_eval t)) ?_
  rw [requirements,run_array_cons,run_array_cons,
    wanted_eval (cs:=t.task.here) rfl,wanted_eval (cs:=t.task.there) rfl]
  rfl

def reduction := after pack compilation

/-- A single deterministic program, independent of the input signature.
Both the result and the execution cost have polynomial bounds. -/
theorem reduction_eval (t : Input s) :
    reduction.run (Enc.input t) = Enc.theory (Target.reduce t) := by
  rw [reduction,run_after,compile_eval,pack_eval]
  rfl

theorem polynomial_reduction :
    ∃ f : Prog, ∃ p, Polynomial p ∧ ∀ (s) (t : Input s),
      f.run (Enc.input t) = Enc.theory (Target.reduce t) ∧
      f.time (Enc.input t) ≤ p (Enc.input t).mass ∧
      (Enc.theory (Target.reduce t)).mass ≤ p (Enc.input t).mass :=
  ⟨reduction,_,reduction.poly,fun _ t =>
    ⟨reduction_eval t,(reduction.bounded _).2,by rw [← reduction_eval]; exact (reduction.bounded _).1⟩⟩

end ModalDL.Time.Compiler
