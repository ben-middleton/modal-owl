import ModalDL.Transducer.Table

namespace ModalDL.Transducer.Device
open Time Prog Stack
noncomputable section
variable (m : Device)

def input := map (op .serialize copy)
  (tests current 1 (lit (number (m.symbol true))) (lit (number (m.symbol false))))

theorem input_eval (x) : m.input.run x = D.seq number (x.word.map m.symbol) := by
  apply map_to (a:=switch) rfl
  intro b _
  cases b <;> simp [switch]

open Classical in
def initTape (i : m.I) := if i=m.data then m.input else num 0

def start := both (lit (number m.begin)) (array ((Finite.all m.I).map m.initTape))

theorem start_eval (x) : m.start.run x=m.code (m.initial x) := by
  rw [start,run_both,code]
  apply congrArg (D.pair (number m.begin))
  apply array_eval
  intro i
  by_cases h : i=m.data <;> simp [initTape,h,input_eval,initial,D.seq]

def printing := table (Finite.all m.Γ) number current
  (fun y => lit (.seq switch (m.display y).toList))

def write := decode (bind (m.tape m.data) m.printing)

theorem print_eval (z : m.Config) : (bind (m.tape m.data) m.printing).run (m.code z) =
    .seq switch (m.output z) := by
  apply bind_to (k:=fun y => (m.display y).toList) (m.tape_eval z _)
  intro i _
  rw [printing,table_eval unique (Finite.mem i) rfl]; rfl

theorem write_eval (z : m.Config) (y : D) (e : m.output z=y.word) :
    m.write.run (m.code z)=y := by
  apply decode_eval
  rw [print_eval,e]

end
end ModalDL.Transducer.Device
