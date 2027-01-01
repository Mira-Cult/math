import OrdinalAnalysisAdaptersPAClockReflection436.CompleteSourceOldPoint
import OrdinalAnalysisAdaptersPAClockReflection436.FullSourceInductionLocal
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.Preproof.CompleteSource
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Induction PALogic.Spec.PA.Signed.Preproof
open PALogic.Spec.PA.NumericSyntax.Model PALogic.Spec.PA.Certificate.NumericalCheck.Model
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M:Type}[Ops M][Model M]
private theorem nL (a b:Nat)(h:a≠b):(lit a:M)≠lit b:=fun e=>h (litInjective a b e)

theorem prefixStageCases (p d:M)(h:UnifiedSource.Guard3 p d):
    (ProperPrefix.stage p=lit 1∨ProperPrefix.stage p=lit 2∨ProperPrefix.stage p=lit 3)∨ProperPrefix.stage p=lit 4:=by
  obtain ⟨n,hn,eq⟩:=Aperture.Graded.ArrowFloor.Model.belowLit 5 _ h.2.2.2.2.1
  have nz:n≠0:=by intro a;subst n;have bad:=h.2.2.2.1;rw [eq] at bad;exact notLT _ bad
  have cs:n=1∨n=2∨n=3∨n=4:=by omega
  rw [eq]
  rcases cs with rfl|rfl|rfl|rfl
  · exact .inl (.inl rfl)
  · exact .inl (.inr (.inl rfl))
  · exact .inl (.inr (.inr rfl))
  · exact .inr rfl

theorem inductionPrefixPoint (grow:PR 1)(gg:GrowLaw (M:=M) grow)(p i d:M)(h:UnifiedSource.Guard3 p d):
    Point grow (UnifiedSource.leafM (lit 3) p d) i:=by
  apply oldSourcePoint grow (lit 3) p d i (.inr (.inr (.inr (.inl ⟨rfl,h⟩)))) (.inr (.inr (.inl rfl)))
  · intro z;exact False.elim (nL 3 0 (by decide) z)
  · have hi:=FullSource.inductionPrefixResult p i d
    have hz:=FullSource.inductionPrefixResult p Z d
    dsimp only at hi hz
    rw [hi.1,hi.2.1,hi.2.2,hz.1,hz.2.1,hz.2.2]
    rcases prefixStageCases p d h with hs|hs
    · have ne:ProperPrefix.stage p≠lit 4:=by
        rcases hs with e|e|e <;> rw [e] <;> first | exact nL 1 4 (by decide) | exact nL 2 4 (by decide) | exact nL 3 4 (by decide)
      simp only [ite_eq_right ne]
      exact FullSource.inductionPrefixOrdinaryPoint grow gg p i d h hs
    · simp only [hs,ite_eq_left rfl]
      exact FullSource.inductionUniversalPoint grow gg p i d h hs

#print axioms inductionPrefixPoint
end PALogic.Spec.PA.Signed.Preproof.CompleteSource
