import LaverEmbeddingPeriods.RelReflect

/-! Check the free slots and exact tree sizes of the two emitted
formulas without any external plugin. "bits" counts are not claimed. -/
set_option autoImplicit false
open LaverCopy.SetImage

namespace LaverCopy.Traces.Binary.Controls

def bounded : Form → Nat → Bool
  | .mem i j,n | .eq i j,n => decide (i<n) && decide (j<n)
  | .all p,n | .ex p,n => bounded p (n+1)
  | .and a b,n | .or a b,n | .imp a b,n | .bi a b,n => bounded a n && bounded b n

def nodes : Form → Nat
  | .mem _ _ | .eq _ _ => 1
  | .all p | .ex p => nodes p + 1
  | .and a b | .or a b | .imp a b | .bi a b => nodes a + nodes b + 1

set_option maxHeartbeats 1600000 in
theorem slots :
    bounded judge 3 = true ∧ bounded judge 2 = false ∧
    bounded (smallForm judge) 3 = true ∧ bounded (smallForm judge) 2 = false := by
  decide +kernel

#print axioms slots
set_option maxHeartbeats 1600000 in
theorem sizes : nodes judge = 1507 ∧ nodes (smallForm judge) = 4548 := by
  decide +kernel

#print axioms sizes
#check sizes

end LaverCopy.Traces.Binary.Controls
