import ArithmeticCodingMathlib.SerialPRFold
import ArithmeticCodingMathlib.NumericCourse
import L2Logic.CodedSyntaxDecode

/-! Primitive-recursive raw-code syntax operations using the published
Cantor pairing. The PR witnesses refer to actual numerical codes. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.CodedOmega
open ArithmeticCodingMathlib PALogic.Spec.PA

theorem pair_prim : Primrec₂ pair := Aperture.ComputabilityBridge.pairPrim
theorem unpair_prim : Primrec unpair :=
  Aperture.ComputabilityBridge.firstPrim.pair Aperture.ComputabilityBridge.secondPrim

theorem pair_bounds (a b : Nat) : a≤pair a b ∧ b≤pair a b := by
  have t (n : Nat) : n≤Aperture.Batch.tri n := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => simp [Aperture.Batch.tri]
  unfold pair Aperture.Batch.encode
  have h:=t (a+b)
  omega

theorem pair_left_lt (a b : Nat) (ha : 0<a) : b<pair a b := by
  have t (n : Nat) : n≤Aperture.Batch.tri n := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => simp [Aperture.Batch.tri]
  unfold pair Aperture.Batch.encode
  have h':=t (a+b)
  omega

#print axioms pair_prim
#print axioms unpair_prim
#print axioms pair_left_lt
end L2Logic.CodedOmega

namespace ArithmeticCodingMathlib
/-- Reuse the published word decoder PR witness. -/
theorem unpack_prim : Primrec Aperture.KB.unpack := Aperture.ComputabilityBridge.unpackPrim
end ArithmeticCodingMathlib
