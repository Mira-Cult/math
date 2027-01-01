import OrdinalAnalysisAdaptersBuchholzPi11Proof436.LiteralAtomicGuards
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open Aperture.Bridge ParameterFreeReaders Numeric
open Aperture.PRA.Object (Fm)
open L2Logic.Arithmetized L2Logic.L2 L2Logic.ACA0.Context
open L2Logic.Pi11CA0.Accessibility

/-- Exact residual finite quantifier-free PRA formula roster of the
actual (compressed) unrestricted typed-reader source proof.
Both arithmetic literals and mixed row equality leaves are covered. -/
noncomputable def originalAtomicPRARoster (p : PR 3)
    {t : ParameterFreeReaders.Term} {A : Ty} (h : Typed [] t A) : List Fm :=
  (h.compressedAnalyticSource p).atomicRoster.map
    (fun Δ=>praClause (augmentedHistoryPR p t) p (atomicGuards Δ))

theorem originalTypedHistoryWOOfPRA (p : PR 3)
    {t : ParameterFreeReaders.Term} {A : Ty} (h : Typed [] t A)
    (certificates : ∀ f∈originalAtomicPRARoster p h,
      Aperture.PRA.Object.Derives Aperture.PRA.Object.plain [] f) :
    L2Logic.Pi11CA0.Derives (originalHistoryWOFormula p t) := by
  apply originalTypedHistoryWOOfAtomicRoster p h
  intro Δ hΔ n ts Γ _ hd
  exact atomicGuardsPRA (T:=L2Logic.Pi11CA0.Extra) (augmentedHistoryPR p t) p Δ
    (certificates _ (List.mem_map.mpr ⟨Δ,hΔ,rfl⟩)) ts Γ hd

#print axioms originalTypedHistoryWOOfPRA
end ParameterFreeReaders.Buchholz.ID.Candidates
