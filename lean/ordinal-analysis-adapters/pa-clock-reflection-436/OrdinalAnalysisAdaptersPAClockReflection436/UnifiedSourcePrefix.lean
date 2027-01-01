import OrdinalAnalysisAdaptersPAClockReflection436.UnifiedSourceInduction
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace PALogic.Spec.PA.Signed.Preproof.UnifiedSource
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Preproof
open PALogic.Spec.PA.Signed.Induction
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open Aperture.PRA.LiteralDiagonal.Model Aperture.PRA.LiteralDiagonal.StepDown
open Aperture.PRA.LiteralDiagonal.StepDown.SmallRank
open OrdinalProperties.Goodstein.Model BeeperPA.Ordinal.Coding.Model
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M:Type}[Ops M][Model M]
local notation "oneOrd"=>consN (Z:M) Z
private theorem nL (a b:Nat)(h:a≠b):(lit a:M)≠lit b:=fun e=>h (litInjective a b e)

theorem prefixNextGuard (p d:M)(h:Guard3 p d)
    (live:ProperPrefix.stage p=lit 1∨ProperPrefix.stage p=lit 2∨ProperPrefix.stage p=lit 3):
    Guard3 (ProperPrefix.nextPrefix p) d:=by
  have recP:ProperPrefix.mkM (ProperPrefix.stage p) (ProperPrefix.frame p)=p:=decodePair _
  have nextFrame:ProperPrefix.frame (ProperPrefix.nextPrefix p)=ProperPrefix.frame p:=by
    rw [ProperPrefix.nextPrefixExact,ProperPrefix.frameRead]
  have nextStage:ProperPrefix.stage (ProperPrefix.nextPrefix p)=S (ProperPrefix.stage p):=by
    rw [ProperPrefix.nextPrefixExact,ProperPrefix.stageRead]
  have mono:∀ b:M, member b (ProperPrefix.endM p)→member b (ProperPrefix.endM (ProperPrefix.nextPrefix p)):=by
    intro b old
    rw [←recP] at old ⊢
    rcases live with t|t|t
    · rw [t] at old
      rw [t,(ProperPrefix.local1 _ Z h.1 h.2.2.1).2.2.2];exact memberTail _ _ _ old
    · rw [t] at old
      rw [t,(ProperPrefix.local2 (ProperPrefix.frame p) Z).2.2.2];exact memberTail _ _ _ old
    · rw [t] at old
      rw [t,(ProperPrefix.local3 (ProperPrefix.frame p) Z).2.2.2];exact memberTail _ _ _ old
  unfold Guard3
  rw [nextFrame,nextStage]
  refine ⟨h.1,h.2.1,h.2.2.1,leSucc (leZ _),?_,mono _ h.2.2.2.2.2.1,mono _ h.2.2.2.2.2.2⟩
  rcases live with t|t|t
  · rw [t];exact leSucc (leSucc (leSucc (leZ (lit 2:M))))
  · rw [t];exact leSucc (leSucc (leSucc (leSucc (leZ (O:M)))))
  · rw [t];exact leR _

theorem prefixNextChild (p d c:M)(h:Guard3 p d)
    (live:ProperPrefix.stage p=lit 1∨ProperPrefix.stage p=lit 2∨ProperPrefix.stage p=lit 3):
    let q:=leafM (lit 3) (ProperPrefix.nextPrefix p) d
    properCore leafCheckPR q ∧ ReceiptInfo (ProperPrefix.prefixReceipt p)
      (ordM (leafM (lit 3) p d)) (appendM (ordM q) oneOrd) c:=by
  dsimp only
  refine ⟨leafProper _ _ _ (.inr (.inr (.inr (.inl ⟨rfl,prefixNextGuard p d h live⟩)))),?_⟩
  rw [(fields (lit 3) _ _).2.2.1,(fields (lit 3) _ _).2.2.1]
  unfold ordOf
  simp only [show (lit 3:M)≠Z from Equations.nz _,show (lit 3:M)≠O from nL 3 1 (by decide),nL 3 2 (by decide),ite_false,ite_true]
  exact ProperPrefix.prefixPaid p c live

#print axioms prefixNextChild
end PALogic.Spec.PA.Signed.Preproof.UnifiedSource
