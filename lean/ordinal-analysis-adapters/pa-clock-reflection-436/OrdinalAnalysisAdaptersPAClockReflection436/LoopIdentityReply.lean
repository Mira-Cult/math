import OrdinalAnalysisAdaptersPAClockReflection436.InductionResourceInvariant
import OrdinalAnalysisAdaptersPAClockReflection436.ResourceMembers
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace PALogic.Spec.PA.Signed.Preproof.FullSource
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Preproof
open Aperture.PRA.LiteralDiagonal.Model Aperture.PRA.LiteralDiagonal.StepDown
open Aperture.PRA.LiteralDiagonal.StepDown.SmallRank
open BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M:Type}[Ops M][Model M]
private theorem nL (a b:Nat)(h:a≠b):(lit a:M)≠lit b:=fun e=>h (litInjective a b e)
open Induction in
theorem loopIdentityReply (p i d:M)(h:ProperLoop.SourceGuard p d)(t:modeM (nextM p i)=lit 3):
    Identity.replyM (innerM (nextM p i))=Z:=by
  have live:=h.1.2.1
  cases h.1.1 with
  | loop x a n w ha hb hs=>
    rcases casesZS n with z|⟨u,e⟩
    · rw [z,loopZeroNext];unfold innerM;change Identity.replyM (G (pairN (lit 3) _))=Z;rw [sndPair];exact (Identity.nodeFields _ _ _ _).2.2.2
    · rw [e,loopSuccNext] at t
      by_cases z:i=Z
      · rw [ite_eq_left z,(Induction.nodeFields (Z:M) x a u _).1] at t;exact False.elim (Equations.nz _ t.symm)
      · rw [ite_eq_right z,(Induction.nodeFields (O:M) x a u _).1] at t;exact False.elim (nL 1 3 (by decide) t)
  | witness x a n w ha hp hq hs=>
    rw [witnessNext,(Induction.nodeFields (lit 2:M) x a n _).1] at t
    exact False.elim (nL 2 3 (by decide) t)
  | conj x a n w ha hp hq hc=>
    rw [conjNext]
    split <;> (unfold innerM;change Identity.replyM (G (pairN (lit 3) _))=Z;rw [sndPair];exact (Identity.nodeFields _ _ _ _).2.2.2)
  | identity q hv=>
    rw [show modeM (pairN (lit 3) q)=lit 3 from fstPair _ _] at live
    exact False.elim (notLT _ live)

#print axioms loopIdentityReply
end PALogic.Spec.PA.Signed.Preproof.FullSource
