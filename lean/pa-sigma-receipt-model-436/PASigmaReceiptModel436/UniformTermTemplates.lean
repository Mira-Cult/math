import PASigmaReceiptModel436.UniformConstructors

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open Aperture.Graded.ArrowFloor.Candidate Aperture.Graded.ArrowFloor.Model
open L2Logic.Arithmetized L2Logic.Arithmetized.Relation
open PALogic.Spec.PA.NumericSyntax.Model (evalVar evalZero evalSucc evalAdd evalMul)
variable {M:Type} [Aperture.PRA.Ops M] [Aperture.PRA.Model M]
open scoped Aperture.PRA.Packed

def evalTermR {k:Nat}(t e:PR k) := two termEvalPR t e
def termTag {k:Nat}(n:Nat)(x:PR k) := Aperture.Code.pair (constant n) x

def termVarRel : Relation 0 := .all (.all (eqF (evalTermR (termTag 0 (.proj 1)) (.proj 0)) (two wordGetDPR (.proj 1) (.proj 0))))
def termZeroRel : Relation 0 := .all (eqF (evalTermR (termTag 1 .zero) (.proj 0)) .zero)
def termSuccRel : Relation 0 := .all (.all (eqF (evalTermR (termTag 2 (.proj 1)) (.proj 0)) (inc (evalTermR (.proj 1) (.proj 0)))))
def termAddRel : Relation 0 := .all (.all (.all (eqF (evalTermR (termTag 3 (Aperture.Code.pair (.proj 2) (.proj 1))) (.proj 0)) (add (evalTermR (.proj 2) (.proj 0)) (evalTermR (.proj 1) (.proj 0))))))
def termMulRel : Relation 0 := .all (.all (.all (eqF (evalTermR (termTag 4 (Aperture.Code.pair (.proj 2) (.proj 1))) (.proj 0)) (two mulPR (evalTermR (.proj 2) (.proj 0)) (evalTermR (.proj 1) (.proj 0))))))

theorem termVarValid (B:Nat→M→Prop) : modelHolds B termVarRel Fin.elim0 := by
  unfold termVarRel evalTermR termTag
  simp only [modelHolds,eqModel,twoE,pairE,constE,Equations.proj]
  exact evalVar

theorem termZeroValid (B:Nat→M→Prop) : modelHolds B termZeroRel Fin.elim0 := by
  unfold termZeroRel evalTermR termTag
  simp only [modelHolds,eqModel,twoE,pairE,constE,Equations.proj,Equations.zero]
  exact evalZero

theorem termSuccValid (B:Nat→M→Prop) : modelHolds B termSuccRel Fin.elim0 := by
  unfold termSuccRel evalTermR termTag
  simp only [modelHolds,eqModel,twoE,pairE,constE,Equations.proj,Aperture.PRA.incE]
  exact evalSucc

theorem termAddValid (B:Nat→M→Prop) : modelHolds B termAddRel Fin.elim0 := by
  unfold termAddRel evalTermR termTag
  simp only [modelHolds,eqModel,twoE,pairE,constE,Equations.proj,Aperture.PRA.addE]
  exact evalAdd

theorem termMulValid (B:Nat→M→Prop) : modelHolds B termMulRel Fin.elim0 := by
  unfold termMulRel evalTermR termTag
  simp only [modelHolds,eqModel,twoE,pairE,constE,Equations.proj]
  exact evalMul
end PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt
open _root_.PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model

theorem termVarDerives : PALogic.Spec.PA.Derives (L2Logic.PAOnly.erase (termVarRel.compile Fin.elim0)):=closedRelationDerives _ (fun _ _ _ B _=>termVarValid B)
theorem termZeroDerives : PALogic.Spec.PA.Derives (L2Logic.PAOnly.erase (termZeroRel.compile Fin.elim0)):=closedRelationDerives _ (fun _ _ _ B _=>termZeroValid B)
theorem termSuccDerives : PALogic.Spec.PA.Derives (L2Logic.PAOnly.erase (termSuccRel.compile Fin.elim0)):=closedRelationDerives _ (fun _ _ _ B _=>termSuccValid B)
theorem termAddDerives : PALogic.Spec.PA.Derives (L2Logic.PAOnly.erase (termAddRel.compile Fin.elim0)):=closedRelationDerives _ (fun _ _ _ B _=>termAddValid B)
theorem termMulDerives : PALogic.Spec.PA.Derives (L2Logic.PAOnly.erase (termMulRel.compile Fin.elim0)):=closedRelationDerives _ (fun _ _ _ B _=>termMulValid B)
#print axioms termVarDerives
#print axioms termZeroDerives
#print axioms termSuccDerives
#print axioms termAddDerives
#print axioms termMulDerives
end PALogic.Spec.PA.NumericSyntax.SigmaReceipt
