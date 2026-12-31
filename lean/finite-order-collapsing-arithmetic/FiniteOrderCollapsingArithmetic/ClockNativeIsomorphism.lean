import FiniteOrderCollapsingArithmetic.ClockNativeBijection
import OrdinalAnalysis.Notation

namespace FiniteTrace.ClockNative.Parity
open Aperture.PRA
open StagedBH OrdinalAnalysis
open Raw

def hostOrder : Order (Term Trace) where
  legal a := zeroStage a ∧ ∃ g, legal spec g a=true
  before a b := compare spec a b=.lt

def numericOrder : Order Nat where
  legal n := at1 legalCode n=1
  before a b := at2 strictCode a b=1

noncomputable def hostToNumeric (a : hostOrder.Carrier) : numericOrder.Carrier :=
  ⟨encode a.1,(legal_full_parity a.1 a.2.1).mpr a.2.2⟩

theorem numericForward_exists (n : numericOrder.Carrier) :
    ∃ a : hostOrder.Carrier, hostToNumeric a=n := by
  obtain ⟨a,az,he⟩ := raw_legal_image n.1 n.2
  have hl : ∃ g, legal spec g a=true := (legal_full_parity a az).mp (he.symm ▸ n.2)
  exact ⟨⟨a,az,hl⟩,Subtype.ext he⟩

noncomputable def numericToHost (n : numericOrder.Carrier) : hostOrder.Carrier :=
  Classical.choose (numericForward_exists n)

theorem hostToNumeric_injective (a b : hostOrder.Carrier) (h : hostToNumeric a=hostToNumeric b) : a=b :=
  Subtype.ext (encode_injective a.1 b.1 a.2.1 b.2.1 (congrArg Subtype.val h))

theorem hostToNumeric_exact (a b : hostOrder.Carrier) :
    numericOrder.lt (hostToNumeric a) (hostToNumeric b) ↔ hostOrder.lt a b := by
  change at2 strictCode (encode a.1) (encode b.1)=1 ↔ compare spec a.1 b.1=.lt
  rw [strict_raw_parity (encode a.1) (encode b.1) ((legal_full_parity a.1 a.2.1).mpr a.2.2) ((legal_full_parity b.1 b.2.1).mpr b.2.2),
    compare_parity a.1 b.1 a.2.1 b.2.1]
  cases compare spec a.1 b.1 <;> decide

/-- Actual literal raw order isomorphic to the union of all finite
clock-history cutoffs, not only the canonical marker image. -/
noncomputable def clockNativeOrderIso : Capability.Notation.OrderIsomorphism hostOrder numericOrder where
  forward := ⟨hostToNumeric,hostToNumeric_injective,hostToNumeric_exact⟩
  inverse := numericToHost
  leftInverse a :=
    hostToNumeric_injective _ _ (Classical.choose_spec (numericForward_exists (hostToNumeric a)))
  rightInverse n := Classical.choose_spec (numericForward_exists n)

def clockNativeDecision : DecisionOps numericOrder where
  legalCheck n := at1 legalCode n == 1
  lessCheck a b := at2 strictCode a b == 1
  legalExact _ := beq_iff_eq
  lessExact _ _ _ _ := beq_iff_eq

#print axioms clockNativeOrderIso
#print axioms clockNativeDecision
end FiniteTrace.ClockNative.Parity
