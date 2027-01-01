import OrdinalAnalysisAdaptersPAClockReflection436.EliminationLocal
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
namespace PALogic.Spec.PA.Signed.Preproof
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open BeeperPA.Ordinal.Coding.Model PALogic.Spec.PA.Signed
open Aperture.PRA.LiteralDiagonal.StepDown (ReceiptInfo)
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable
/-- R always reduces against the disjunctive/existential side.
For a conjunctive/universal cut formula the two original proof
premises must be swapped, and the cut formula complemented. -/
def swapCutPR :PR 1 :=
  let tag:=one first (two principalPR (.proj 0) .zero)
  eqIf tag (constant 1) (constant 1) (eqIf tag (constant 3) (constant 1) .zero)
def swapCut (A:M):Prop:=at1 swapCutPR A=O
theorem swapCutExact (A:M):swapCut A↔viewTag A Z=O∨viewTag A Z=lit 3 := by
  unfold swapCut swapCutPR at1
  simp only [eqIfE',oneE,twoE,Equations.proj,fE,constE,Equations.zero]
  change (if viewTag A Z=O then (O:M) else if viewTag A Z=lit 3 then O else Z)=O↔_
  by_cases a:viewTag A Z=O <;> by_cases b:viewTag A Z=lit 3 <;>
    simp [a,b,show (Z:M)≠O from fun q=>Equations.nz _ q.symm]
def eCutOrientPR :PR 3 :=
  let A:=PR.proj (0:Fin 3)
  let l:=PR.proj (1:Fin 3)
  let r:=PR.proj (2:Fin 3)
  eqIf (one swapCutPR A) (constant 1)
    (three eCutOfPR (one flipPR A) r l) (three eCutOfPR A l r)
def eCutOrient (A l r:M):M:=at3 eCutOrientPR A l r
theorem eCutOrientExact (A l r:M):eCutOrient A l r=
    if swapCut A then eCutOf (flipM A) r l else eCutOf A l r := by
  unfold eCutOrient eCutOrientPR at3
  simp only [eqIfE',oneE,Equations.proj,constE,Aperture.PRA.Packed.Parametric.threeEActual]
  rfl
theorem eCutOrientEnd (A l r p:M)(hv:signedValid A)
    (hl:unaryIntro (flipM A) (endM p) (endM l))(hr:unaryIntro A (endM p) (endM r)):
    subSeq (endM (eCutOrient A l r)) (endM (eliminate p)) := by
  rw [eCutOrientExact]
  by_cases h:swapCut A
  · rw [ite_eq_left h]
    exact eCutOfEnd _ _ _ _ (by rwa [flipInvolution _ hv]) hl
  · rw [ite_eq_right h];exact eCutOfEnd _ _ _ _ hl hr
theorem eCutOrientDegree (A l r p:M)(hv:signedValid A)(hA:cutRank A≤ₚcutM p)(hl:cutM l≤ₚcutM p)(hr:cutM r≤ₚcutM p):
    cutM (eCutOrient A l r)≤ₚcutM (eliminate p) := by
  rw [eCutOrientExact]
  by_cases h:swapCut A
  · rw [ite_eq_left h]
    exact eCutOfDegree _ _ _ _ (by rw [cutRankFlip _ hv];exact hA) hr hl
  · rw [ite_eq_right h];exact eCutOfDegree _ _ _ _ hA hl hr
theorem eCutOrientOrdinal (A l r:M)(h:ordM l=ordM r):
    ordM (eCutOrient A l r)=consN (ordM l) (consN (ordM l) Z) := by
  rw [eCutOrientExact]
  by_cases q:swapCut A
  · rw [ite_eq_left q,eCutOfOrdinal _ _ _ h.symm,←h]
  · rw [ite_eq_right q,eCutOfOrdinal _ _ _ h]
theorem eCutOrientReceipt (s A l r p k:M)(h:ReceiptInfo s (ordM p) (appendM (ordM l) (consN Z Z)) k)
    (eq:ordM l=ordM r)(v:validM (ordM l)=O)(hk:lit 2≤ₚk):
    ReceiptInfo (at2 Aperture.PRA.LiteralDiagonal.StepDown.eCutReceiptPR s (ordM l))
      (ordM (eliminate p)) (appendM (ordM (eCutOrient A l r)) (consN Z Z)) k := by
  rw [eCutOrientOrdinal _ _ _ eq,←eCutOfOrdinal A l r eq]
  exact eCutOfReceipt _ _ _ _ _ _ h eq v hk
#print axioms swapCutExact
#print axioms eCutOrientEnd
#print axioms eCutOrientDegree
#print axioms eCutOrientReceipt
end PALogic.Spec.PA.Signed.Preproof
