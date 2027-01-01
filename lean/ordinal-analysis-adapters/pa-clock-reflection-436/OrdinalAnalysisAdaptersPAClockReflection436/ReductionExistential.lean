import OrdinalAnalysisAdaptersPAClockReflection436.ReductionPadding
import OrdinalAnalysisAdaptersPAClockReflection436.ReceiptExistential
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.Preproof
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.LiteralDiagonal.Model
open BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Model
open PALogic.Spec.PA.Signed
open Aperture.PRA.LiteralDiagonal.StepDown (ReceiptInfo plusOnMesh meshDown liftPrefixBounded stepOrder)
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable

def rResourcePR :PR 4 :=
  let i:=PR.proj (0:Fin 4)
  let A:=PR.proj (1:Fin 4)
  let l:=PR.proj (2:Fin 4)
  let r:=PR.proj (3:Fin 4)
  three logicalCutPR (memberPR i) (.comp padInvertedPR (fun j=>.proj j)) (three logicalReducePR A l r)
def rResourceChild (i A l r:M):M:=eval rResourcePR (push i (push A (push l (push r Fin.elim0))))

def rMatrixPR :PR 3 :=
  let q:=three logicalReducePR (.proj 0) (.proj 1) (.proj 2)
  three accNodePR .zero (one Aperture.PRA.LiteralDiagonal.StepDown.identityPR (incOrdinal (one ordP q))) q
def rMatrixChild (A l r:M):M:=at3 rMatrixPR A l r

theorem rResourceExact (i A l r:M):rResourceChild i A l r=
    logicalCutM (pairN (lit 2) i) (atPad i A l r) (logicalReduceM A l r) := by
  unfold rResourceChild rResourcePR
  rw [Aperture.PRA.Packed.Parametric.threeEActual]
  simp only [memberPR,pairE,constE,Equations.proj,Equations.comp,Aperture.PRA.Packed.Parametric.threeEActual]
  have eq:(fun j:Fin 4=>push i (push A (push l (push r Fin.elim0))) j)=push i (push A (push l (push r Fin.elim0))):=rfl
  rw [eq]
  rfl
theorem rMatrixExact (A l r:M):rMatrixChild A l r=
    padNode (Aperture.PRA.LiteralDiagonal.StepDown.identityReceipt (appendM (ordM (logicalReduceM A l r)) (consN Z Z)))
      (logicalReduceM A l r) := by
  unfold rMatrixChild rMatrixPR at3 incOrdinal
  simp only [Aperture.PRA.Packed.Parametric.threeEActual,oneE,twoE,Equations.proj,Equations.zero,incE,pairE]
  rfl

/-- Actual end-sequent inclusion for the auxiliary resource cut:
the added absence and membership literals are both removed, leaving
only the inverted matrix as an allowed extra formula. -/
theorem rResourceEnd (i A b l r child:M)
    (_hI:viewTag (flipM A) i=lit 3)
    (hB:branchOf (flipM A) i=flipM b)
    (hC:unaryIntro (pairN (lit 2) i) (endM r) (endM child)):
    unaryIntro (flipM b) (sequentCut A (endM l) (endM r)) (endM (rResourceChild i A l child)) := by
  rw [rResourceExact,(logicalCutFields _ _ _).1,(logicalReduceFields _ _ _).1,padInvertedExact,(padNodeFields _ _).1,
    (logicalInvertFields _ _ _).1]
  intro p hp
  have flipRes:flipM (pairN (lit 2:M) i)=pairN (lit 3) i:=flipTwo i
  rcases (memberCut _ _ _ _).mp hp with ⟨left,ne⟩|⟨right,ne⟩
  · rw [inversionEndMember,hB] at left
    rw [flipRes] at ne
    rcases left with ⟨_,e⟩|e|q
    · exact False.elim (ne e)
    · exact (memberCons _ _ _).mpr (.inl e.symm)
    · exact (memberCons _ _ _).mpr (.inr ((memberCut _ _ _ _).mpr (.inl q)))
  · rcases (memberCut _ _ _ _).mp right with h|⟨h,na⟩
    · exact (memberCons _ _ _).mpr (.inr ((memberCut _ _ _ _).mpr (.inl h)))
    · rcases (memberCons _ _ _).mp (hC p h) with e|q
      · exact False.elim (ne e.symm)
      · exact (memberCons _ _ _).mpr (.inr ((memberCut _ _ _ _).mpr (.inr ⟨q,na⟩)))

theorem rMatrixEnd (A b l r child:M)(hC:unaryIntro b (endM r) (endM child)):
    unaryIntro b (sequentCut A (endM l) (endM r)) (endM (rMatrixChild A l child)) := by
  rw [rMatrixExact,(padNodeFields _ _).1,(logicalReduceFields _ _ _).1]
  exact reduceCommute _ _ _ _ _ hC

theorem rResourceOrdinal (i A l child k:M)(v:validM (ordM child)=O)(nz:ordM child≠Z)
    (mesh:validM (appendM (ordM l) (ordM child))=O):
    ordM (rResourceChild i A l child)=appendM (ordM (logicalReduceM A l child)) (consN Z Z) := by
  rw [rResourceExact,(logicalCutFields _ _ _).2.1,(padInvertedFields i A l child k v nz mesh).2.1]

theorem rMatrixOrdinal (A l child:M)(v:validM (appendM (ordM (logicalReduceM A l child)) (consN Z Z))=O):
    ordM (rMatrixChild A l child)=appendM (ordM (logicalReduceM A l child)) (consN Z Z) := by
  rw [rMatrixExact,(padNodeFields _ _).2.1,
    (Aperture.PRA.LiteralDiagonal.StepDown.identityInfo _ v).2.1]

/-- Actual R principal existential step receipt, from the original
right-hand Step with equal-premise two-unit debt. -/
theorem rExistentialStep (s A l r child k:M)
    (h:ReceiptInfo s (ordM r) (appendM (appendM (ordM child) (consN Z Z)) (consN Z Z)) k)
    (mesh:validM (appendM (ordM l) (ordM r))=O)(v:validM (ordM child)=O):
    ReceiptInfo (at2 Aperture.PRA.LiteralDiagonal.StepDown.prefixReceiptPR (ordM l) s)
      (ordM (logicalReduceM A l r))
      (appendM (appendM (ordM (logicalReduceM A l child)) (consN Z Z)) (consN Z Z)) k := by
  have htop:=((Aperture.PRA.LiteralDiagonal.StepDown.stepLocal s).mp h.1).2.1
  rw [h.2.2.1] at htop
  have le:=stepOrder s h.1
  rw [h.2.1,h.2.2.1] at le
  have h' := liftPrefixBounded (a:=ordM l) h mesh (meshDown _ _ _ mesh htop le)
  have leC:Aperture.PRA.LiteralDiagonal.StepDown.weakM (ordM child) (ordM r):=by
    have i1:=ordinalIncrementStrict (ordM child)
    have i2:=ordinalIncrementStrict (appendM (ordM child) (consN Z Z))
    have i3:=lessTrans _ _ _ i1 i2
    rcases le with e|lt
    · exact .inr (e ▸ i3)
    · exact .inr (lessTrans _ _ _ i3 lt)
  have mc:=meshDown _ _ _ mesh v leC
  rw [(logicalReduceFields _ _ _).2.1,(logicalReduceFields _ _ _).2.1,
    plusOnMesh _ _ mesh,plusOnMesh _ _ mc]
  simp only [appendAssoc] at h' ⊢
  exact h'
#print axioms rResourceEnd
#print axioms rMatrixEnd
#print axioms rResourceOrdinal
#print axioms rMatrixOrdinal
#print axioms rExistentialStep
end PALogic.Spec.PA.Signed.Preproof
