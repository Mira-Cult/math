import OrdinalAnalysisAdaptersPAModel436.PALogicalAlphaNormalFree

/-! Primitive-recursive proof printer for the actual numeric alpha
normalizer. The course table stores only the two proof codes. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
namespace PALogic.Spec.PA.Certificate.NumericalCheck.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Course Aperture.Bridge Aperture.Code
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Aperture.PRA.Model M]
attribute [local simp] oneE twoE fE gE fstPair sndPair constE Equations.proj Equations.zero chooseE incE condZ pairE rowParam rowI rowPK rowPA rowPL rowPR

def logicalOldForm (a : PR 3) := canonF a
def logicalNewForm (a : PR 3) := canonF (two logicalAlphaRawPR a pParam)
def logicalForwardAt (a : PR 3) := one first (pLook a)
def logicalBackwardAt (a : PR 3) := one second (pLook a)

def logicalAlphaProofAtom : PR 3 :=
  let c := identityCode (logicalOldForm pI)
  Aperture.Code.pair c c
def logicalAlphaProofImp : PR 3 :=
  let p := logicalOldForm pL
  let q := logicalOldForm pR
  let p' := logicalNewForm pL
  let q' := logicalNewForm pR
  Aperture.Code.pair
    (impCongrProof p p' q q' (logicalBackwardAt pL) (logicalForwardAt pR))
    (impCongrProof p' p q' q (logicalForwardAt pL) (logicalBackwardAt pR))
def logicalAlphaProofNeg : PR 3 :=
  let p := logicalOldForm pA
  let q := logicalNewForm pA
  Aperture.Code.pair (negCongrProof q p (logicalBackwardAt pA)) (negCongrProof p q (logicalForwardAt pA))
def logicalAlphaProofAll : PR 3 :=
  let p := logicalOldForm pR
  let q := logicalNewForm pR
  let x := pL
  let y := logicalAlphaName
  let a := mkAll x p
  let b := mkAll x q
  let c := mkAll y (mkSubst q x (mkVar y))
  Aperture.Code.pair
    (impChainProof a b c (allLiftProof x p q (logicalForwardAt pR)) (alphaForwardProof x y q))
    (impChainProof c b a (alphaBackwardProof x y q) (allLiftProof x q p (logicalBackwardAt pR)))
def logicalAlphaProofStep : PR 3 :=
  eqIf pK (constant 3) logicalAlphaProofImp
    (eqIf pK (constant 4) logicalAlphaProofNeg
      (eqIf pK (constant 5) logicalAlphaProofAll logicalAlphaProofAtom))
def logicalAlphaProofPR : PR 2 := paramCoursePR logicalAlphaProofStep

theorem logicalAlphaProofEval (n o : M) : at2 logicalAlphaProofPR n o = eval logicalAlphaProofStep (pRow logicalAlphaProofStep n o) := by
  rw [logicalAlphaProofPR,paramCourseExact];rfl

theorem logicalAlphaProofAtomEq (k : Nat) (a b o : M) (h:k=0 ∨ k=1) :
    at2 logicalAlphaProofPR (pairN (lit k) (pairN a b)) o =
      eval logicalAlphaProofAtom (pRow logicalAlphaProofStep (pairN (lit k) (pairN a b)) o) := by
  rcases h with rfl|rfl <;> rw [logicalAlphaProofEval] <;> unfold logicalAlphaProofStep <;>
    simp only [eqIfE',rowPK,constE,litEqM,show ¬(0:Nat)=3 by decide,show ¬(0:Nat)=4 by decide,
      show ¬(0:Nat)=5 by decide,show ¬(1:Nat)=3 by decide,show ¬(1:Nat)=4 by decide,
      show ¬(1:Nat)=5 by decide,ite_false]
theorem logicalAlphaProofImpEq (a b o : M) :
    at2 logicalAlphaProofPR (pairN (lit 3) (pairN a b)) o =
      eval logicalAlphaProofImp (pRow logicalAlphaProofStep (pairN (lit 3) (pairN a b)) o) := by
  rw [logicalAlphaProofEval];unfold logicalAlphaProofStep
  simp only [eqIfE',rowPK,constE,litEqM,ite_true]
theorem logicalAlphaProofNegEq (a o : M) :
    at2 logicalAlphaProofPR (pairN (lit 4) a) o =
      eval logicalAlphaProofNeg (pRow logicalAlphaProofStep (pairN (lit 4) a) o) := by
  rw [logicalAlphaProofEval];unfold logicalAlphaProofStep
  simp only [eqIfE',rowPK,constE,litEqM,show ¬(4:Nat)=3 by decide,ite_false,ite_true]
theorem logicalAlphaProofAllEq (x a o : M) :
    at2 logicalAlphaProofPR (pairN (lit 5) (pairN x a)) o =
      eval logicalAlphaProofAll (pRow logicalAlphaProofStep (pairN (lit 5) (pairN x a)) o) := by
  rw [logicalAlphaProofEval];unfold logicalAlphaProofStep
  simp only [eqIfE',rowPK,constE,litEqM,show ¬(5:Nat)=3 by decide,show ¬(5:Nat)=4 by decide,ite_false,ite_true]

def LogicalAlphaAccepted (n o : M) : Prop :=
  VProof (F (at2 logicalAlphaProofPR n o)) (impCodeN n (at2 logicalAlphaRawPR n o)) ∧
  VProof (G (at2 logicalAlphaProofPR n o)) (impCodeN (at2 logicalAlphaRawPR n o) n)

theorem logicalOldEval (a : PR 3) (v : Fin 3→M) :
    eval (logicalOldForm a) v=canonFN (eval a v) := canonFE _ _
theorem logicalNewEval (a : PR 3) (v : Fin 3→M) :
    eval (logicalNewForm a) v=canonFN (at2 logicalAlphaRawPR (eval a v) (eval pParam v)) := by rw [logicalNewForm,canonFE,twoE]

#print axioms logicalAlphaProofAllEq
end PALogic.Spec.PA.Certificate.NumericalCheck.Model
