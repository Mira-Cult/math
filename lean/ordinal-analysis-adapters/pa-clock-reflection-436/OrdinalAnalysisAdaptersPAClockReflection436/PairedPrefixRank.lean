import OrdinalAnalysisAdaptersPAClockReflection436.PairedPrefixStepRead
import OrdinalAnalysisAdaptersPAClockReflection436.PairedPrefixTarget
import OrdinalAnalysisAdaptersPAClockReflection436.MacroPrefixBounds
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9000000
namespace PALogic.Spec.PA.Signed.PairedPrefix
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed
open PALogic.Spec.PA.Signed.NormalizedIdentity (normalM viewM)
open PALogic.Spec.PA.Signed.Preproof
open Aperture.PRA.LiteralDiagonal.Model Aperture.PRA.LiteralDiagonal.StepDown
open Aperture.PRA.LiteralDiagonal.StepDown.SmallRank
open BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable
private theorem ln (a b:Nat)(h:a≠b):(lit a:M)≠lit b:=fun e=>h (litInjective a b e)

theorem rankValid (s:M):validM (rankM s)=O:=by rw [rankExact];exact SmallRank.rankValid _ _

theorem commonRoom (f:M)(h:sourceValid f)(ht:tag f=lit 7∨tag f=lit 9):lit 2≤ₚcommonM f:=by
  rcases ht with t|t
  · rw [commonM,ite_eq_left t]
    exact leTrans (leSucc (leSucc (leZ _))) ((normMaxLe _ _ _).mp (leR _)).2
  · rw [commonM,ite_eq_right (by rw [t];exact ln 9 7 (by decide)),pairTailM,ite_eq_right (by rw [t];exact ln 9 7 (by decide))]
    by_cases z:F (eq9M f)=Z
    · rw [ite_eq_left z];exact leR _
    · rw [ite_eq_right z]
      rcases eq9State f h t with a|a
      · exact leTrans (leStep _) (PairedProper.tailLarge _ (eq9Target f h t a.1).1)
      · exact False.elim (z a.1)

theorem tailAt (s:M)(n:Nat)(t:stage s=lit n):tail s=commonM (frame s)⊕ₚlit (4-n):=by
  rw [tailExact,t,MacroPrefix.litSub]

theorem tailLarge (s d:M)(h:Valid s d):lit 2≤ₚtail s:=by
  have ht:tag (frame s)=lit 7∨tag (frame s)=lit 9:=h.2.2.1.elim (fun z=>.inl z.1) (fun z=>.inr z.1)
  rw [tailExact]
  have b:commonM (frame s)≤ₚcommonM (frame s)⊕ₚ(lit 4⊖ₚstage s):=by
    have e:=leAddLeft (commonM (frame s)) (leZ (lit 4⊖ₚstage s));rwa [addZ] at e
  exact leTrans (commonRoom _ h.1 ht) b


#print axioms rankValid
#print axioms tailLarge
end PALogic.Spec.PA.Signed.PairedPrefix
