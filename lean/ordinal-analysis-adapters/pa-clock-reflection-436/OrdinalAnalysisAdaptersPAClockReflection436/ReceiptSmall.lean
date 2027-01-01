import OrdinalAnalysisAdaptersPAClockReflection436.ReceiptZero
import OrdinalAnalysisAdaptersPAClockReflection436.ReceiptIdentity
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
namespace Aperture.PRA.LiteralDiagonal.StepDown
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.Packed.Rows Aperture.PRA.Packed.Course
open Aperture.PRA.LiteralDiagonal.Model
open BeeperPA.Ordinal.Coding BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Coded OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable

def oneReceiptPR :PR 1:=
  two composeReceiptPR
    (two prefixReceiptPR (singletonOrdinal (hd (.proj 0))) (one zeroReceiptPR (tl (.proj 0))))
    (one omegaReceiptPR (one zeroReceiptPR (hd (.proj 0))))
def oneReceipt (a:M):M:=at1 oneReceiptPR a
theorem oneReceiptExact (e r:M):oneReceipt (consN e r)=
    at2 composeReceiptPR (at2 prefixReceiptPR (consN e Z) (zeroReceipt r))
      (at1 omegaReceiptPR (zeroReceipt e)) := by
  unfold oneReceipt oneReceiptPR at1
  simp only [twoE,oneE,Equations.proj,singletonOrdinal,incE,pairE,Equations.zero,headE,tailE,show push (consN e r) Fin.elim0 0=consN e r from rfl,headCons,tailCons]
  rfl
theorem oneReceiptInfo (a:M)(v:validM a=O)(nz:a≠Z):
    stepAccept (oneReceipt a)∧topM (oneReceipt a)=a∧bottomM (oneReceipt a)=consN Z Z∧baseM (oneReceipt a)=Z := by
  rcases splitWord a with z|⟨e,r,eq⟩
  · exact False.elim (nz z)
  · rw [eq] at v ⊢
    have ve:validM e=O:=(validParts _ _ v).1
    have vr:validM r=O:=(validParts _ _ v).2.1
    rw [oneReceiptExact]
    exact composeInfo (prefixZeroInfo (zeroReceiptInfo r vr) v) (omegaZeroInfo (zeroReceiptInfo e ve))

/-- Base-zero receipt to one from an arbitrary nonzero legal
CNF, followed by exponent lift when needed. -/
theorem omegaOneReceiptInfo (a:M)(v:validM a=O)(nz:a≠Z):
    let s:=at1 omegaReceiptPR (oneReceipt a)
    stepAccept s∧topM s=consN a Z∧bottomM s=consN (consN Z Z) Z∧baseM s=Z := by
  dsimp only
  have h:=oneReceiptInfo a v nz
  refine ⟨omegaReceiptAccepted _ h.1,?_⟩
  rw [omegaReceiptExact]
  obtain ⟨_,ht,hb,hbase,_⟩:=nodeFields (lit 3:M) (consN (topM (oneReceipt a)) Z) (consN (bottomM (oneReceipt a)) Z) (baseM (oneReceipt a)) Z (oneReceipt a) Z
  rw [ht,hb,hbase,h.2.1,h.2.2.1,h.2.2.2]
  exact ⟨rfl,rfl,rfl⟩
#print axioms oneReceiptInfo
#print axioms omegaOneReceiptInfo
end Aperture.PRA.LiteralDiagonal.StepDown
