import ModalDL.Circuit.Lookup

namespace ModalDL.Circuit
open Time

namespace Indices

def code (v : Nat × D) := pair (unary v.1) v.2.word
def goal (v : Nat × D) := ((List.range v.1).foldr (fun n t => D.pair (.num n) t) v.2).word
def step (v : Nat × D) :=
  if !(unary v.1).isEmpty then true::code (v.1-1,.pair (.num (v.1-1)) v.2)
  else false::v.2.word
def room (v : Nat × D) := 2*v.1+1+4*(v.2.mass+v.1*(2+v.1))

theorem correct : Fast code goal := by
  have l : Fast code (fun v => unary v.1) := Fast.first
  have r : Fast code (fun v => v.2.word) := Fast.second
  have d : Fast code (fun v => unary (v.1-1)) :=
    l.tail.congr fun v => by cases v.1 <;> simp [unary,List.replicate_succ]
  have s : Fast code step :=
    l.isCons.cond ((d.pair (d.fromUnary.numeral.fork r)).cons true) (r.cons false)
  apply s.descend Prod.fst room .var
    (.add .var (.mul (.const 4) (.add .var (.mul .var (.add (.const 2) .var)))))
  · rintro ⟨k,t⟩
    have := t.word_size
    have := mass_word t
    simp only [code,room,pair_length,unary_length,id_eq]
    have := Nat.mul_le_mul (show k ≤ 2*k+1+t.word.length by omega)
      (show 2+k ≤ 2+(2*k+1+t.word.length) by omega)
    omega
  rintro ⟨_|k,t⟩
  · left; rfl
  refine .inr ⟨(k,D.pair (.num k) t),by simp [step],?_,Nat.lt_succ_self _,?_⟩
  · simp [goal,List.range_succ]
  · have := Nat.log2_le_self k
    simp only [room,D.mass,Nat.succ_mul,Nat.add_succ,Nat.mul_succ]
    omega

end Indices

theorem Fast.range {I} {x : I → Word} {n : I → Nat} (g : Fast x (fun i => unary (n i))) :
    Fast x (fun i => (D.indices (n i)).word) := by
  apply ((g.pair (nil _)).trans (Indices.correct.pre fun i => (n i,D.num 0))).congr
  intro i
  unfold Indices.goal D.indices
  generalize List.range (n i)=l
  suffices l.foldr (fun n t => D.pair (.num n) t) (.num 0) = D.seq D.num l from
    congrArg D.word this
  induction l <;> simp [D.seq, *]

theorem primitive (o : Op) : computes o.run := by
  have g := Fast.reflD
  have a := g.leftD
  have b := g.rightD
  cases o with
  | serialize => exact g.serialize
  | left => exact a
  | right => exact b
  | shape => exact g.isPair.value
  | le => exact (a.natD.le b.natD).ifD (Fast.constantD _ (.num 1)) (Fast.nil _)
  | add => exact (a.natD.plus b.natD).numeral
  | mul => exact (a.natD.times b.natD).numeral
  | log => exact g.natD.log.numeral
  | mass => exact g.mass.fromUnary.numeral
  | length => exact g.sizeD.numeral
  | sum => exact g.sum
  | range => exact (a.natD.clip b.mass).range
  | chain => exact b.rightD.chain (a.fork b.leftD)
  | append => exact a.appendD b
  | concat => exact g.concat
  | unique => exact g.unique
  | index => exact (b.index a).numeral
  | get => exact b.lookup a.natD

end ModalDL.Circuit
