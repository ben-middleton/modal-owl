import ModalDL.PolynomialSize

/-! Oriented role grammars, inverse closure, regularity and simplicity.
We use both orientations of 'zone' as a single letter. The packing
includes an explicit symmetry axiom and this identification is sound. -/
namespace ModalDL.Roles
open DL Target

abbrev Rules (A : Type) := A → List A → Prop
variable {A B : Type} {s : Sig} {m : Nat}

def backwards (inv : A → A) (w : List A) := w.reverse.map inv

def Orient (inv : A → A) (w : List A) (a : A) : Rules A :=
  fun r u => (r = a ∧ u = w) ∨ (r = inv a ∧ u = backwards inv w)

def fromLaw : RoleLaw s → Rules (Role s)
  | .incl _ .top => fun _ _ => False
  | .incl w a => Orient Role.inv w a
  | .apart _ _ => fun _ _ => False

def source (rs : List (RoleLaw s)) : Rules (Role s) :=
  fun a w => ∃ r ∈ rs, fromLaw r a w

inductive Fresh (s : Sig) (m : Nat)
  | home | spoke (a : Person s) | step (i : Digit s m) | witness (i : Fin m)
deriving DecidableEq

inductive Node (s : Sig) (m : Nat)
  | base (r : Role s)
  | aux (r : Fresh s m) (rev : Bool)
  | universal
deriving DecidableEq

def Node.inv : Node s m → Node s m
  | .base r => .base r.inv
  | .aux r v => .aux r (!v)
  | .universal => .universal

def forward : Letter s m → Node s m
  | .old r => .base (.fwd r)
  | .zone => .base .top
  | .home => .aux .home false
  | .spoke a => .aux (.spoke a) false
  | .step i => .aux (.step i) false
  | .witness i => .aux (.witness i) false

def norm : Op s m → Node s m
  | .fwd r => forward r
  | .rev r => (forward r).inv
  | .bot => .base .bot
  | .top => .universal

@[simp] theorem norm_relabel (r : Role s) : norm (relabel (m:=m) r) = .base r :=
  by cases r <;> rfl

def fromAx : Ax s m → Rules (Node s m)
  | .incl w r => Orient Node.inv (w.map norm) (norm r)
  | _ => fun _ _ => False

def target (l : Theory s m) : Rules (Node s m) :=
  fun a w => ∃ r ∈ l, fromAx r a w

def pair (s : Sig) (m : Nat) : List (Node s m) := [.aux .home false,.aux .home true]

inductive Extend (R : Rules (Role s)) : Node s m → List (Node s m) → Prop
  | old {r w} : R r w → Extend R (.base r) (w.map .base)
  | localTop : Extend R (.base .top) (pair s m)
  | unitTop : Extend R (.base .top) [.base .top]

theorem mapped (r : RoleLaw s) (a : Node s m) (w) :
    fromAx (roleRule r) a w ↔
      ∃ i u, fromLaw r i u ∧ a = .base i ∧ w = u.map .base := by
  cases r with
  | apart => simp [roleRule,fromAx,fromLaw]
  | incl rs b =>
    cases b with
    | top => simp [roleRule,fromAx,fromLaw]
    | _ =>
      simp only [roleRule,fromAx,fromLaw,Orient,backwards,List.map_map,← List.map_reverse,
        Function.comp_def,norm_relabel,Node.inv]
      constructor
      · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
        · exact ⟨_,_,.inl ⟨rfl,rfl⟩,rfl,rfl⟩
        · exact ⟨_,_,.inr ⟨rfl,rfl⟩,rfl,by rw [List.map_map]; rfl⟩
      · rintro ⟨i,u,(⟨rfl,rfl⟩|⟨rfl,rfl⟩),rfl,rfl⟩
        · exact .inl ⟨rfl,rfl⟩
        · exact .inr ⟨rfl,by rw [List.map_map]; rfl⟩

theorem target_nil (a : Node s m) (w) : target [] a w ↔ False := by simp [target]

theorem target_append (l u : Theory s m) (a) (w) :
    target (l ++ u) a w ↔ target l a w ∨ target u a w := by
  simp only [target,List.mem_append,or_and_right,exists_or]

theorem target_cons (r : Ax s m) (l) (a) (w) :
    target (r :: l) a w ↔ fromAx r a w ∨ target l a w := by
  simp only [target,List.mem_cons,or_and_right,exists_or,exists_eq_left]

theorem target_map (l : List A) (f : A → Ax s m) (a) (w) :
    target (l.map f) a w ↔ ∃ i ∈ l, fromAx (f i) a w := by
  constructor
  · rintro ⟨r,h,g⟩
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    exact ⟨i,hi,g⟩
  · rintro ⟨i,hi,g⟩
    exact ⟨_,List.mem_map_of_mem hi,g⟩

theorem target_loop (l : List A) (f : A → Theory s m) (a) (w) :
    target (l.flatMap f) a w ↔ ∃ i ∈ l, target (f i) a w := by
  constructor
  · rintro ⟨r,h,hr⟩
    obtain ⟨i,hi,e⟩ := List.mem_flatMap.mp h
    exact ⟨i,hi,r,e,hr⟩
  · rintro ⟨i,hi,r,e,hr⟩
    exact ⟨r,List.mem_flatMap.mpr ⟨i,hi,e⟩,hr⟩

theorem from_data (f : P s → Data s) (r) (a : Node s m) (w) :
    fromAx (dataLaw f r) a w ↔ False := by cases r <;> rfl

theorem target_data (t : Flat s m) (a) (w) : target (dataRules t) a w ↔ False := by
  simp [dataRules,target_append,target_loop,target_map,target_cons,target_nil,from_data,
    sampleRules,shadowRules]
  simp [fromAx]

theorem target_packed (t : Flat s m) :
    target (pack t) = Extend (source t.task.roles) := by
  funext a w
  apply propext
  simp only [pack,target_append,target_data,layout,digitRules,nameRules,carry,target_cons,
    target_loop,target_map,target_nil,keyRules,keyRule,subRules,uniform,globalAt,demands,
    demand,wanted,symmetric,fromAx,and_false,or_false,false_or,exists_false]
  constructor
  · rintro ((h|⟨r,hr,k⟩)|h)
    · rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> exact .localTop
    · obtain ⟨i,u,g,rfl,rfl⟩ := (mapped ..).mp k
      exact .old ⟨r,hr,g⟩
    · rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> exact .unitTop
  · intro g
    cases g with
    | old h =>
      obtain ⟨r,hr,q⟩ := h
      exact .inl (.inr ⟨r,hr,(mapped ..).mpr ⟨_,_,q,rfl,rfl⟩⟩)
    | localTop => exact .inl (.inl (.inl ⟨rfl,rfl⟩))
    | unitTop => exact .inr (.inl ⟨rfl,rfl⟩)

end ModalDL.Roles
