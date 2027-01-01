import OrdinalAnalysisAdaptersPAClockReflection436.MeshAddition
import OrdinalAnalysisAdaptersPAClockReflection436.LogicalInversion
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.Preproof
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.LiteralDiagonal.Model
open BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Model
open PALogic.Spec.PA.Signed
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
open Aperture.PRA.LiteralDiagonal.StepDown (ReceiptInfo plusOnMesh oneReceiptInfo stepOrder liftPrefixBounded meshDown oneOrdinalValid oneReceipt)
attribute [local instance] Classical.propDecidable
/-- Acc at resource zero retains the exact side sequent and source
cut degree. Its ordinal is the actual accepted receipt top. -/
def padNode (s p:M):M:=at3 accNodePR Z s p
theorem padNodeExact (s p:M):padNode s p=
    nodeM (lit 2) (endM p) (Aperture.PRA.LiteralDiagonal.StepDown.topM s)
      (cutM p) (accM p) Z s p Z := by
  unfold padNode accNodePR accEndPR at3
  simp only [nodeExact,constE,oneE,Equations.proj,Equations.zero,chooseE]
  have v0:push Z (push s (push p Fin.elim0)) 0=Z:=rfl
  have v1:push Z (push s (push p Fin.elim0)) 1=s:=rfl
  have v2:push Z (push s (push p Fin.elim0)) 2=p:=rfl
  rw [v0,v1,v2,condZ]
  rfl
theorem padNodeFields (s p:M):
    endM (padNode s p)=endM p∧
    ordM (padNode s p)=Aperture.PRA.LiteralDiagonal.StepDown.topM s∧
    cutM (padNode s p)=cutM p∧accM (padNode s p)=accM p := by
  rw [padNodeExact]
  exact ⟨(nodeFields _ _ _ _ _ _ _ _ _).2.1,(nodeFields _ _ _ _ _ _ _ _ _).2.2.1,(nodeFields _ _ _ _ _ _ _ _ _).2.2.2.1,(nodeFields _ _ _ _ _ _ _ _ _).2.2.2.2.1⟩

/-- The actual R principal case pads the inversion of the left
premise at ordinal α to the common premise ordinal α+β, using
the explicit base-zero receipt β→1 inside a valid meshed prefix. -/
def padLeftReceiptPR :PR 2 :=
  two Aperture.PRA.LiteralDiagonal.StepDown.prefixReceiptPR (.proj 0)
    (one Aperture.PRA.LiteralDiagonal.StepDown.oneReceiptPR (.proj 1))
theorem padLeftReceiptExact (a b:M):at2 padLeftReceiptPR a b=
    at2 Aperture.PRA.LiteralDiagonal.StepDown.prefixReceiptPR a
      (Aperture.PRA.LiteralDiagonal.StepDown.oneReceipt b) := by
  unfold padLeftReceiptPR at2
  simp only [twoE,oneE,Equations.proj]
  rfl
theorem padLeftReceiptInfo (a b k:M)(vb:validM b=O)(bn:b≠Z)
    (mesh:validM (appendM a b)=O):
    ReceiptInfo (at2 padLeftReceiptPR a b) (Aperture.PRA.LiteralDiagonal.Model.plusM a b)
      (appendM a (consN Z Z)) k := by
  rw [padLeftReceiptExact,plusOnMesh _ _ mesh]
  have h:=oneReceiptInfo b vb bn
  have info:ReceiptInfo (oneReceipt b) b (consN Z Z) k:=
    ⟨h.1,h.2.1,h.2.2.1,by rw [h.2.2.2];exact leZ _⟩
  have w:=stepOrder _ h.1
  rw [h.2.1,h.2.2.1] at w
  exact liftPrefixBounded info mesh (meshDown a b (consN Z Z) mesh oneOrdinalValid w)

/-- PR constructor for the equalized left premise of a lower
principal cut. Inputs are the branch index, original cut formula,
left proof and the actual right-premise child proof. -/
def padInvertedPR :PR 4 :=
  let i:=PR.proj (0:Fin 4)
  let A:=PR.proj (1:Fin 4)
  let l:=PR.proj (2:Fin 4)
  let r:=PR.proj (3:Fin 4)
  three accNodePR .zero (two padLeftReceiptPR (one ordP l) (one ordP r))
    (three logicalInvertPR i (one flipPR A) l)
def atPad (i A l r:M):M:=eval padInvertedPR (push i (push A (push l (push r Fin.elim0))))
theorem padInvertedExact (i A l r:M):atPad i A l r=
    padNode (at2 padLeftReceiptPR (ordM l) (ordM r)) (logicalInvert i (flipM A) l) := by
  unfold atPad padInvertedPR
  rw [Aperture.PRA.Packed.Parametric.threeEActual]
  simp only [twoE,oneE,Equations.proj,Equations.zero,Aperture.PRA.Packed.Parametric.threeEActual]
  rfl
theorem padInvertedFields (i A l r k:M)
    (vr:validM (ordM r)=O)(rn:ordM r≠Z)(mesh:validM (appendM (ordM l) (ordM r))=O):
    endM (atPad i A l r)=inversionEnd i (flipM A) (endM l)∧
    ordM (atPad i A l r)=ordM (logicalReduceM A l r)∧
    cutM (atPad i A l r)=cutM l∧accM (atPad i A l r)=O∧
    ReceiptInfo (at2 padLeftReceiptPR (ordM l) (ordM r)) (ordM (atPad i A l r)) (appendM (ordM (logicalInvert i (flipM A) l)) (consN Z Z)) k := by
  rw [padInvertedExact]
  have p:=padNodeFields (at2 padLeftReceiptPR (ordM l) (ordM r)) (logicalInvert i (flipM A) l)
  have I:=logicalInvertFields i (flipM A) l
  have info:=padLeftReceiptInfo (ordM l) (ordM r) k vr rn mesh
  rw [p.1,I.1,p.2.1,p.2.2.1,I.2.2.1,p.2.2.2,I.2.2.2,I.2.1,(logicalReduceFields _ _ _).2.1,info.2.1]
  exact ⟨rfl,rfl,rfl,rfl,info⟩
#print axioms padNodeFields
#print axioms padLeftReceiptInfo
#print axioms padInvertedFields
end PALogic.Spec.PA.Signed.Preproof
