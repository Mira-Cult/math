import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HereditaryRawRecode
import ArithmeticCoding.IndexedCourse
set_option autoImplicit false
namespace FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host
open Aperture.Bridge Aperture.Code Aperture.KB

/-- The preceding numerical table is read only at earlier raw codes. -/
def previous (n table a : Nat) : Nat :=
  if a < n then ((unpack table)[n-1-a]?).getD 0 else 0

/-- Literal PR step realizing an already defined hereditary label map on
the actual packed predecessor table, including the off-domain zero guard. -/
structure RawRecoderPR (labelMap : (Nat → Nat) → Nat → Nat) where
  step : PR 2
  stepExact : ∀ n table,test step n table=labelMap (previous n table) n

namespace RawRecoderPR
variable {labelMap : (Nat → Nat) → Nat → Nat} (R : RawRecoderPR labelMap)

def code : PR 1 := coursePR R.step

theorem exact (n : Nat) : unary R.code n=rawRecoder labelMap n := by
  induction n using Nat.strongRecOn with
  | ind n ih=>
    rw [code,coursePRExact,R.stepExact,rawRecoder]
    congr 1
    funext a
    unfold previous
    by_cases h:a < n
    · rw [ite_eq_left h,dite_eq_left h,unpack_pack,valueTableLookup R.step n a h]
      change test R.step a (pack (valueTable R.step a))=rawRecoder labelMap a
      rw [←coursePRExact]
      exact ih a h
    · simp [h]

#print axioms exact
end RawRecoderPR
end FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host

