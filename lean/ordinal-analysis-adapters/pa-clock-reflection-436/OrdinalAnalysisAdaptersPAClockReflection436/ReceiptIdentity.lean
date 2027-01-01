import OrdinalAnalysisAdaptersPAClockReflection436.StepDownConstructors
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.LiteralDiagonal.StepDown
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.LiteralDiagonal.Model
open BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Model OrdinalProperties.Goodstein.Coded
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
/-- Literal reflexivity receipt using the existing Fund and Prefix tags,
not an added unchecked identity constructor. -/
def identityPR :PR 1:=two prefixReceiptPR (.proj 0) (two fundReceiptPR .zero .zero)
def identityReceipt (a:M):M:=at1 identityPR a
theorem identityExact (a:M):identityReceipt a=at2 prefixReceiptPR a (at2 fundReceiptPR Z Z) := by
  unfold identityReceipt identityPR at1
  simp only [twoE,Equations.proj,Equations.zero]
  rfl
theorem identityInfo (a:M)(v:validM a=O):
    stepAccept (identityReceipt a)∧topM (identityReceipt a)=a∧bottomM (identityReceipt a)=a∧baseM (identityReceipt a)=Z := by
  let f:=at2 fundReceiptPR (Z:M) Z
  have h:stepAccept f:=fundReceiptAccepted Z Z validZero
  have fields:topM f=Z∧bottomM f=Z∧baseM f=Z:=by
    dsimp only [f]
    rw [fundReceiptExact]
    obtain ⟨_,ht,hb,hbase,_⟩:=nodeFields (Z:M) Z (fundM Z Z) Z Z Z Z
    rw [ht,hb,hbase,fundZero]
    exact ⟨rfl,rfl,rfl⟩
  rw [identityExact]
  change stepAccept (at2 prefixReceiptPR a f)∧_
  refine ⟨prefixReceiptAccepted a f h ?_ ?_,?_⟩
  · rw [fields.1,appendRightZero];exact v
  · rw [fields.2.1,appendRightZero];exact v
  rw [prefixReceiptExact]
  obtain ⟨_,ht,hb,hbase,_⟩:=nodeFields (lit 2:M) (appendM a (topM f)) (appendM a (bottomM f)) (baseM f) a f Z
  rw [ht,hb,hbase,fields.1,fields.2.1,fields.2.2,appendRightZero]
  exact ⟨rfl,rfl,rfl⟩
#print axioms identityInfo
end Aperture.PRA.LiteralDiagonal.StepDown
