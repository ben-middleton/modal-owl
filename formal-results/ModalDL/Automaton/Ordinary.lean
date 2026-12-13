import ModalDL.Automaton.Alphabet

/-! Supply a correct, explicit automaton for every oriented role in a
succinctly presented ordinary input. This step changes neither axioms
nor datatype interpretation. -/
namespace ModalDL.Regex.Emit
open DL Target Time Prog Compiler Decision

def supply : Prog :=
  both copy.left.left (both copy.left.right
    (after (allMachines copy.left copy.right) (both (after decoder copy.left.right) copy.right)))

theorem expansion (d : Datatypes) : (ordinary d .double).Expands (ordinary d .single) := by
  obtain ⟨p,hp,b⟩ := exponential
  refine ⟨supply,_,hp.comp decoder.poly,?_⟩
  rintro ⟨schema,s,m,t,_|bank⟩ ⟨h,ready⟩
  · let a : OrdinaryInput := ⟨schema,s,m,t,some (prepare t)⟩
    refine ⟨a,⟨h,prepare_correct t h⟩,Iff.rfl,?_⟩
    let input := D.pair schema (Enc.theory t)
    have sz := (decoder.bounded (Enc.theory t)).1
    rw [decoder_eval] at sz
    have hfit := fits (grammar t) Enc.orient (Nat.le_trans sz (decoder.poly.mono input.right_le))
    intro z hz
    change supply.run (.pair input z) =
      .pair schema (.pair (Enc.theory t) (Enc.newBank (prepare t)))
    simp only [supply,run_both,run_left,run_right,run_after,run_copy,input,D.fst,D.snd,decoder_eval]
    exact pair_congr rfl (pair_congr rfl (b (grammar t) Enc.orient orient_inj _ hfit z hz))
  · contradiction

theorem ordinary_upper {d : Datatypes} (h : Member .single (ordinary d .single)) :
    Member .double (ordinary d .double) :=
  h.expand (expansion d)

end ModalDL.Regex.Emit
