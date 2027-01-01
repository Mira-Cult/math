import OrdinalAnalysisAdaptersBuchholzPi11Proof436.CompressedLiteralRows
import ParameterFreeReadersCoding.VirtualTypedSource
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open Aperture.Bridge ParameterFreeReaders Numeric
open L2Logic.Arithmetized L2Logic.L2 L2Logic.ACA0.Context
open L2Logic.Pi11CA0.Accessibility

/-- The exact arbitrary original named reader proof translates to L2
under its literal finite comprehension bank. All ordinary logical,
induction, closure and leastness rules are discharged. Only the
*actual finite atomic-roster derivations* remain to be supplied. -/
theorem compressedLiteralTop {T : L2Form→Prop} (p : PR 3)
    {D : List NamedTy} {t : ParameterFreeReaders.Term} {A : NamedTy}
    (bank : Acyclic D) (h : PositiveTyped D [] t A)
    (atoms : ∀ q∈(virtualNamedHistory p bank h).atomicRoster,
      RelativeSequent T (augmentedHistoryPR p t) p ((compressedRowData bank p t).map rowSpec) q) :
    Deriv T ((compressedRowData bank p t).map rowSpec) (.mem .zero 0) :=
  relativeTopProof (virtualNamedHistory p bank h) (compressedLiteralRows bank p t) atoms

theorem originalTypedLiteralTop {T : L2Form→Prop} (p : PR 3)
    {t : ParameterFreeReaders.Term} {A : Ty} (h : Typed [] t A)
    (atoms : ∀ q∈(h.compressedAnalyticSource p).atomicRoster,
      RelativeSequent T (augmentedHistoryPR p t) p
        ((compressedRowData h.analyticCompilation.acyclic p t).map rowSpec) q) :
    Deriv T ((compressedRowData h.analyticCompilation.acyclic p t).map rowSpec) (.mem .zero 0) :=
  compressedLiteralTop p h.analyticCompilation.acyclic h.analyticCompilation.positive atoms

#print axioms compressedLiteralTop
#print axioms originalTypedLiteralTop
end ParameterFreeReaders.Buchholz.ID.Candidates
