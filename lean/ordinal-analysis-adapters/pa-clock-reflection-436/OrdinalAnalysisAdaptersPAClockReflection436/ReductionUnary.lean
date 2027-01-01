import OrdinalAnalysisAdaptersPAClockReflection436.ReductionPadding
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
namespace PALogic.Spec.PA.Signed.Preproof
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.LiteralDiagonal.Model
open BeeperPA.Ordinal.Coding.Model PALogic.Spec.PA.Signed
open Aperture.PRA.LiteralDiagonal.StepDown (ReceiptInfo rOrdinaryReceipt)
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable

/-- Actual single-disjunct (or polarity flip) R principal child
selector. Branch 0 is the padded inversion; every other branch
is the recursive R on the selected right child. The original
disjunction witness is the fixed numerical parameter i. -/
def rUnaryChildPR :PR 5 :=
  let A:=PR.proj (1:Fin 5)
  let l:=PR.proj (2:Fin 5)
  let r:=PR.proj (3:Fin 5)
  let j:=PR.proj (4:Fin 5)
  chooseZero j (.comp padInvertedPR (fun q=>.proj (Fin.castSucc q)))
    (three logicalReducePR A l r)
def rUnaryChild (i A l r j:M):M:=eval rUnaryChildPR (push i (push A (push l (push r (push j Fin.elim0)))))
theorem rUnaryChildExact (i A l r j:M):
    rUnaryChild i A l r j=if j=Z then atPad i A l r else logicalReduceM A l r := by
  unfold rUnaryChild rUnaryChildPR
  rw [chooseE,Equations.proj]
  change cond j _ _=_
  by_cases z:j=Z
  · have hcond (b c:M):cond j b c=b:=by rw [z,condZ]
    rw [hcond,ite_eq_left z,Equations.comp]
    have eq:(fun q:Fin 4=>eval (PR.proj (Fin.castSucc q)) (push i (push A (push l (push r (push j Fin.elim0))))))=push i (push A (push l (push r Fin.elim0))):=by
      funext t
      rw [Equations.proj]
      refine Fin.cases ?_ (fun q=>Fin.cases ?_ (fun u=>Fin.cases ?_ (fun v=>Fin.cases ?_ (fun z=>Fin.elim0 z) v) u) q) t <;> rfl
    rw [eq]
    rfl
  · rw [condNZ z,ite_eq_right z,Aperture.PRA.Packed.Parametric.threeEActual]
    simp only [Equations.proj]
    rfl

theorem rUnaryChildEnd (i A b l r child j:M)
    (hI:viewTag (flipM A) i≠lit 3)
    (hB:branchOf (flipM A) i=flipM b)
    (hC:unaryIntro b (endM r) (endM child)):
    unaryIntro (if j=Z then flipM b else b) (sequentCut A (endM l) (endM r)) (endM (rUnaryChild i A l child j)) := by
  rw [rUnaryChildExact]
  by_cases z:j=Z
  · rw [ite_eq_left z,ite_eq_left z,padInvertedExact,(padNodeFields _ _).1,(logicalInvertFields _ _ _).1]
    intro p hp
    rw [inversionEndMember] at hp
    rcases hp with ⟨e,_⟩|e|q
    · exact False.elim (hI e)
    · rw [hB] at e
      exact (memberCons _ _ _).mpr (.inl e.symm)
    · exact (memberCons _ _ _).mpr (.inr ((memberCut _ _ _ _).mpr (.inl q)))
  · rw [ite_eq_right z,ite_eq_right z,(logicalReduceFields _ _ _).1]
    exact reduceCommute _ _ _ _ _ hC

theorem rUnaryChildOrdinal (i A l child j k:M)
    (v:validM (ordM child)=O)(nz:ordM child≠Z)(mesh:validM (appendM (ordM l) (ordM child))=O):
    ordM (rUnaryChild i A l child j)=ordM (logicalReduceM A l child) := by
  rw [rUnaryChildExact]
  by_cases z:j=Z
  · rw [ite_eq_left z,(padInvertedFields i A l child k v nz mesh).2.1]
  · rw [ite_eq_right z]

theorem rUnaryStep (s A l r child k:M)
    (h:ReceiptInfo s (ordM r) (appendM (ordM child) (consN Z Z)) k)
    (mesh:validM (appendM (ordM l) (ordM r))=O)(v:validM (ordM child)=O):
    ReceiptInfo (at2 Aperture.PRA.LiteralDiagonal.StepDown.prefixReceiptPR (ordM l) s)
      (ordM (logicalReduceM A l r)) (appendM (ordM (logicalReduceM A l child)) (consN Z Z)) k := by
  rw [(logicalReduceFields _ _ _).2.1,(logicalReduceFields _ _ _).2.1]
  exact rOrdinaryReceipt _ _ _ _ _ h mesh v
#print axioms rUnaryChildExact
#print axioms rUnaryChildEnd
#print axioms rUnaryChildOrdinal
#print axioms rUnaryStep
end PALogic.Spec.PA.Signed.Preproof
