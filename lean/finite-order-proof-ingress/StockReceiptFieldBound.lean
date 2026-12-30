import StockQuoteSyntaxSizes

/-! Bit-length input dimension for a deterministic selected proof tape.
Expression-node counts alone cannot bound nominal numbers and slots. -/
namespace StockReceiptFieldBound
open Z3Source RichGentzen StockQuoteSyntaxSizes

def highest : E → Nat
  | .slot i => i
  | .p s i => max s i
  | .zero | .bot => 0
  | .succ a | .neg a => highest a
  | .abs s a | .all s a => max s (highest a)
  | .add a b | .mul a b | .eq a b | .ap a b | .conj a b =>
    max (highest a) (highest b)

theorem upField (a : E) (i : Nat) : highest (a.up i) ≤ highest a+1 := by
  induction a generalizing i with
  | slot j => simp only [E.up]; split <;> simp only [highest] <;> omega
  | p _ _ | zero | bot => simp [E.up,highest]
  | succ a ih | neg a ih => exact ih i
  | abs s a ih | all s a ih =>
    have h := ih (i+1)
    simp only [E.up,highest]
    omega
  | add a b il ir | mul a b il ir | eq a b il ir | ap a b il ir | conj a b il ir =>
    have l := il i
    have r := ir i
    simp only [E.up,highest]
    omega

theorem plugField (a w : E) (i : Nat) :
    highest (E.plug w i a) ≤ max (highest a) (highest w) := by
  induction a generalizing i with
  | slot j => simp only [E.plug]; split <;> simp only [highest] <;> omega
  | p _ _ | zero | bot => simpa only [E.plug] using Nat.le_max_left (highest _) (highest w)
  | succ a ih | neg a ih => exact ih i
  | abs s a ih | all s a ih =>
    have h := ih (i+1)
    simp only [E.plug,highest]
    omega
  | add a b il ir | mul a b il ir | eq a b il ir | ap a b il ir | conj a b il ir =>
    have l := il i
    have r := ir i
    simp only [E.plug,highest]
    omega

theorem freshField (a : E) : a.roof ≤ highest a+1 := by
  induction a <;> simp only [E.roof,highest] at * <;> omega

def fields : E → Nat
  | .slot _ => 1
  | .p _ _ => 2
  | .zero | .bot => 0
  | .succ a | .neg a => fields a
  | .abs _ a | .all _ a => 1+fields a
  | .add a b | .mul a b | .eq a b | .ap a b | .conj a b => fields a+fields b

theorem widthFields (a : E) : fields a ≤ 2*units a := by
  induction a <;> simp only [fields,units] at * <;> omega

/-- Fixed-width admitted field code. Each expression constructor has a
fixed tag allotment and at most two numeric fields; a prefix length for
this shared width is separate. We make no cryptographic assumption. -/
def fieldCodeBits (tagWidth fieldWidth : Nat) (a : E) : Nat :=
  tagWidth*units a+fieldWidth*fields a

theorem fieldCodeBudget (tagWidth fieldWidth : Nat) (a : E) :
    fieldCodeBits tagWidth fieldWidth a ≤ (tagWidth+2*fieldWidth)*units a := by
  unfold fieldCodeBits
  rw [Nat.add_mul]
  apply Nat.add_le_add_left
  have h := Nat.mul_le_mul_left fieldWidth (widthFields a)
  calc
    _ ≤ fieldWidth*(2*units a) := h
    _ = _ := by rw [← Nat.mul_assoc,Nat.mul_comm fieldWidth 2]

#print axioms upField
#print axioms plugField
#print axioms fieldCodeBudget
end StockReceiptFieldBound
