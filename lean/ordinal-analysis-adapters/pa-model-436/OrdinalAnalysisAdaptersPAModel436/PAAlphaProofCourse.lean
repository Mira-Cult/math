import OrdinalAnalysisAdaptersPAModel436.PAAlphaNormalFree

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

def oldForm (a : PR 3) := canonF a
def newForm (a : PR 3) := canonF (two alphaRawPR a pParam)
def forwardAt (a : PR 3) := one first (pLook a)
def backwardAt (a : PR 3) := one second (pLook a)

def alphaProofAtom : PR 3 :=
  let c := identityCode (oldForm pI)
  Aperture.Code.pair c c
def alphaProofImp : PR 3 :=
  let p := oldForm pL
  let q := oldForm pR
  let p' := newForm pL
  let q' := newForm pR
  Aperture.Code.pair
    (impCongrProof p p' q q' (backwardAt pL) (forwardAt pR))
    (impCongrProof p' p q' q (forwardAt pL) (backwardAt pR))
def alphaProofNeg : PR 3 :=
  let p := oldForm pA
  let q := newForm pA
  Aperture.Code.pair (negCongrProof q p (backwardAt pA)) (negCongrProof p q (forwardAt pA))
def alphaProofAll : PR 3 :=
  let p := oldForm pR
  let q := newForm pR
  let x := pL
  let y := alphaName
  let a := mkAll x p
  let b := mkAll x q
  let c := mkAll y (mkSubst q x (mkVar y))
  Aperture.Code.pair
    (impChainProof a b c (allLiftProof x p q (forwardAt pR)) (alphaForwardProof x y q))
    (impChainProof c b a (alphaBackwardProof x y q) (allLiftProof x q p (backwardAt pR)))
def alphaProofStep : PR 3 :=
  eqIf pK (constant 3) alphaProofImp
    (eqIf pK (constant 4) alphaProofNeg
      (eqIf pK (constant 5) alphaProofAll alphaProofAtom))
def alphaProofPR : PR 2 := paramCoursePR alphaProofStep

theorem alphaProofEval (n o : M) : at2 alphaProofPR n o = eval alphaProofStep (pRow alphaProofStep n o) := by
  rw [alphaProofPR,paramCourseExact];rfl

theorem alphaProofAtomEq (k : Nat) (a b o : M) (h:k=0 ∨ k=1) :
    at2 alphaProofPR (pairN (lit k) (pairN a b)) o =
      eval alphaProofAtom (pRow alphaProofStep (pairN (lit k) (pairN a b)) o) := by
  rcases h with rfl|rfl <;> rw [alphaProofEval] <;> unfold alphaProofStep <;>
    simp only [eqIfE',rowPK,constE,litEqM,show ¬(0:Nat)=3 by decide,show ¬(0:Nat)=4 by decide,
      show ¬(0:Nat)=5 by decide,show ¬(1:Nat)=3 by decide,show ¬(1:Nat)=4 by decide,
      show ¬(1:Nat)=5 by decide,ite_false]
theorem alphaProofImpEq (a b o : M) :
    at2 alphaProofPR (pairN (lit 3) (pairN a b)) o =
      eval alphaProofImp (pRow alphaProofStep (pairN (lit 3) (pairN a b)) o) := by
  rw [alphaProofEval];unfold alphaProofStep
  simp only [eqIfE',rowPK,constE,litEqM,ite_true]
theorem alphaProofNegEq (a o : M) :
    at2 alphaProofPR (pairN (lit 4) a) o =
      eval alphaProofNeg (pRow alphaProofStep (pairN (lit 4) a) o) := by
  rw [alphaProofEval];unfold alphaProofStep
  simp only [eqIfE',rowPK,constE,litEqM,show ¬(4:Nat)=3 by decide,ite_false,ite_true]
theorem alphaProofAllEq (x a o : M) :
    at2 alphaProofPR (pairN (lit 5) (pairN x a)) o =
      eval alphaProofAll (pRow alphaProofStep (pairN (lit 5) (pairN x a)) o) := by
  rw [alphaProofEval];unfold alphaProofStep
  simp only [eqIfE',rowPK,constE,litEqM,show ¬(5:Nat)=3 by decide,show ¬(5:Nat)=4 by decide,ite_false,ite_true]

abbrev impCodeN (p q : M) := canonFN (pairN (lit 3) (pairN p q))
def AlphaAccepted (n o : M) : Prop :=
  VProof (F (at2 alphaProofPR n o)) (impCodeN n (at2 alphaRawPR n o)) ∧
  VProof (G (at2 alphaProofPR n o)) (impCodeN (at2 alphaRawPR n o) n)

theorem oldEval (a : PR 3) (v : Fin 3→M) :
    eval (oldForm a) v=canonFN (eval a v) := canonFE _ _
theorem newEval (a : PR 3) (v : Fin 3→M) :
    eval (newForm a) v=canonFN (at2 alphaRawPR (eval a v) (eval pParam v)) := by rw [newForm,canonFE,twoE]

theorem impEval (p q : PR 3) (v : Fin 3→M) :
    eval (mkImp p q) v=impCodeN (G (eval p v)) (G (eval q v)) := by
  rw [mkImp,canonFE,imp,binModel,rawModel,rawModel]
theorem negEval (p : PR 3) (v : Fin 3→M) :
    eval (mkNeg p) v=canonFN (pairN (lit 4) (G (eval p v))) := by
  rw [mkNeg,canonFE,neg,taggedModel,rawModel]
theorem allEval (x p : PR 3) (v : Fin 3→M) :
    eval (mkAll x p) v=canonFN (pairN (lit 5) (pairN (eval x v) (G (eval p v)))) := by
  rw [mkAll,canonFE,all,binModel,rawModel]

#print axioms alphaProofAllEq
end PALogic.Spec.PA.Certificate.NumericalCheck.Model
