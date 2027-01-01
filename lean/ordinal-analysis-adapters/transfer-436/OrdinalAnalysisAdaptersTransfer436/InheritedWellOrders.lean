import OrdinalAnalysisAdaptersArrowFloorACA436.FixedWidthWF
import OrdinalAnalysisAdaptersACA0WOP436.Dictionary
import OrdinalAnalysisAdaptersTransfer436.HilbertJustification

/-! # Well-ordering certificates in extensions of ACA₀

Search terms · weak-base transport | ordinal exponentiation | fixed-width
arrow floor | uniform well-ordering principle

Both transfers use the ACA₀ Hilbert proof tree unchanged. The two source
proofs use choice. We keep the full-set interpretations of the original
sentences, independently of the coded-model soundness theorems.
-/
set_option autoImplicit false

namespace OrdinalAnalysis.InheritedWellOrders
open HilbertJustification OrdinalAnalysisAdaptersAnalytical436

def extend (T : Spec) :
    Capability.Derivation.SyntacticProofTranslation
      (Calculus.ofNamedBase OrdinalAnalysisAdaptersACA0436.SuccessorWF.base)
      (Calculus.ofNamedBase (analyticalBase T)) id :=
  ⟨(Subsystems.extendACA T).transform, (Subsystems.extendACA T).sound⟩
/-- The compiler introduces no new choice of certificate. -/
theorem sameTree (T : Spec) (c : L2Logic.ACA0.Certificate) (f : L2Logic.L2.Form) :
    (extend T).transform c f = c := rfl

section
open OrdinalAnalysisAdaptersArrowFloorACA436
open Aperture.Graded.ArrowFloor L2Logic.ACA0.PRWellFoundedness

/-- One certificate per fixed width for the actual all-legal arrow-only
history comparator. The width is external to the object formula. -/
noncomputable def fixedWidth (T : Spec) (d : Nat) :
    Capability.Justification.ObjectWF (analyticalBase T) (historyOrder d)
      truth (wfF (program d)) :=
  WeakBaseTransfer.wf (t := truth) (extend T) Iff.rfl (fixedWidthObjectWF d)

end

section
open OrdinalAnalysisAdaptersACA0WOP436 L2Logic.OmegaExponent

/-- A single certificate for all coded strict linear orders. Both the
domain and the comparison are set parameters of the quantified sentence. -/
noncomputable def exponent (T : Spec) :
    Capability.Justification.ObjectOperatorPreservation (analyticalBase T)
      OrderFunctor.exponentWords inputOrder (fun _ => True) truth preservationFormula :=
  WeakBaseTransfer.operator (t := truth) (extend T) Iff.rfl preservationDictionary

end
end OrdinalAnalysis.InheritedWellOrders
