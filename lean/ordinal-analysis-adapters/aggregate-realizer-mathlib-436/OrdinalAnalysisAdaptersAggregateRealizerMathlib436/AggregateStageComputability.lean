import OrdinalAnalysisAdaptersAggregateRealizerMathlib436.ErasedAggregateSynthesis
import NativeQueryComputability.CanonicalCoding

/-! Exact finite signature code and computability of the actual
aggregate stage from local finite formation/join operations. -/
set_option autoImplicit false
namespace NativeLongAsk.OrderSemantic.ErasedSynthesis
open NativeLongAsk OrdinalAnalysis OrderFormation
open NativeQuery.NativeSyntaxPrimcodable
open scoped NativeQuery.NativeSyntaxPrimcodable

def signatureEquiv : Signature ≃ List Kind × List Ty × Ty where
  toFun s := (s.kinds,s.context,s.result)
  invFun p := ⟨p.1,p.2.1,p.2.2⟩
  left_inv s := by cases s; rfl
  right_inv p := by cases p; rfl

instance : Primcodable Signature := Primcodable.ofEquiv _ signatureEquiv

theorem signatureKindsPrim : Primrec Signature.kinds :=
  Primrec.fst.comp (Primrec.of_equiv (e:=signatureEquiv))
theorem signatureContextPrim : Primrec Signature.context :=
  (Primrec.fst.comp Primrec.snd).comp (Primrec.of_equiv (e:=signatureEquiv))
theorem signatureResultPrim : Primrec Signature.result :=
  (Primrec.snd.comp Primrec.snd).comp (Primrec.of_equiv (e:=signatureEquiv))

theorem mkSignaturePrim : Primrec (fun p : List Kind × List Ty × Ty=> (⟨p.1,p.2.1,p.2.2⟩ : Signature)) :=
  Primrec.of_equiv_symm (e:=signatureEquiv)

theorem erasedStageComputable (hs : Computable dependencies) (hj : Computable₂ combine) :
    Computable (fun p : Input × Nat=>erasedStage p.1.1 p.1.2.1 p.2 p.1.2.2) :=
  FiniteBranchingFold.evaluateComputable dependencies (fun _=>none) combine hs (Computable.const none) hj

theorem openStageTermComputable (hs : Computable dependencies) (hj : Computable₂ combine) :
    Computable (fun p : Nat × Nat=>OpenAggregate.openStageTerm p.1 p.2) := by
  have H : Computable (fun p : Nat × Nat=>erasedStage p.1 p.2 p.2 OpenAggregate.openRoot) :=
    (erasedStageComputable hs hj).comp
      (((Computable.fst.pair (Computable.snd.pair (Computable.const OpenAggregate.openRoot)))).pair Computable.snd)
  exact H.of_eq fun p=>erasedOpenTermExact p.1 p.2

#print axioms openStageTermComputable
end NativeLongAsk.OrderSemantic.ErasedSynthesis
