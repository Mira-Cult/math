import StockPABitPrototype

namespace StockPABitTableChecked
open Z3Source

/-- Fixed checked data independent of the original request/root/material. -/
def bits : PAAxiom → Nat × Nat
  | .succNeZero => (161,2)
  | .succInj => (324,4)
  | .addZero => (162,3)
  | .addSucc => (224,4)
  | .mulZero => (162,2)
  | .mulSucc => (226,5)

set_option maxRecDepth 12000 in
theorem witness (a : PAAxiom) : StockPABitPrototype.profile a = bits a := by
  cases a <;> rfl

#print axioms witness
end StockPABitTableChecked
