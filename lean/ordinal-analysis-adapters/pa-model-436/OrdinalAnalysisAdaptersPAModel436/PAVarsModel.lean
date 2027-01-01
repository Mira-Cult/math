import OrdinalAnalysisAdaptersPAModel436.PASyntaxParamModel

/-! Exact dynamic variable-occurrence, free-variable and capture-safety
constructor equations. Literal guard operations are preserved. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
namespace PALogic.Spec.PA.NumericSyntax.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Course
open Aperture.Bridge Aperture.Code
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Aperture.PRA.Model M]
attribute [local simp] oneE twoE fE gE fstPair sndPair constE Equations.proj Equations.zero chooseE incE condZ pairE rowParam rowI rowPK rowPA rowPL rowPR rowPX rowPT litEqM

def orV {k : Nat} (p q : PR k) := chooseZero p q (constant 1)
def andV {k : Nat} (p q : PR k) := chooseZero p .zero q
def negV {k : Nat} (p : PR k) := chooseZero p (constant 1) .zero

private def varStep' := chooseZero pK (eqIf pParam pA (constant 1) .zero)
    (eqIf pK (constant 2) (pLook pA)
      (eqIf pK (constant 3) (orV (pLook pL) (pLook pR))
        (eqIf pK (constant 4) (orV (pLook pL) (pLook pR)) .zero)))
private theorem varStepDef : varStep'=varStep := rfl
private def freeStep' := let atom := orV (two varPR pL pParam) (two varPR pR pParam)
  chooseZero pK atom
    (eqIf pK (constant 1) atom
      (eqIf pK (constant 3) (orV (pLook pL) (pLook pR))
        (eqIf pK (constant 4) (pLook pA)
          (eqIf pK (constant 5) (eqIf pParam pL .zero (pLook pR)) .zero))))
private theorem freeStepDef : freeStep'=freeStep := rfl
private def safeStep' := chooseZero pK (constant 1)
    (eqIf pK (constant 1) (constant 1)
      (eqIf pK (constant 3) (andV (pLook pL) (pLook pR))
        (eqIf pK (constant 4) (pLook pA)
          (eqIf pK (constant 5) (eqIf pX pL (constant 1) (andV (negV (two varPR pT pL)) (pLook pR))) .zero))))
private theorem safeStepDef : safeStep'=safeStep := rfl

private theorem varEval (i u : M) : at2 varPR i u=Aperture.PRA.eval varStep' (pRow varStep i u) := by rw [varPR,paramCourseExact,varStepDef];rfl
private theorem freeEval (i u : M) : at2 freePR i u=Aperture.PRA.eval freeStep' (pRow freeStep i u) := by rw [freePR,paramCourseExact,freeStepDef];rfl
private theorem safeEval (i u : M) : at2 safePR i u=Aperture.PRA.eval safeStep' (pRow safeStep i u) := by rw [safePR,paramCourseExact,safeStepDef];rfl

theorem varVar (x y : M) : at2 varPR (pairN Z x) y=if y=x then S Z else Z := by
  rw [varEval];unfold varStep';rw [chooseE,rowPK,condZ,eqIfE',rowParam,rowPA,constE,Equations.zero];rfl

theorem varZero (y : M) : at2 varPR (pairN (lit 1) Z) y=Z := by
  rw [varEval];unfold varStep';rw [chooseE,rowPK,condNZ (litNZ 1 (by decide))]
  simp only [eqIfE',rowPK,constE,litEqM,show ¬(1:Nat)=2 by decide,show ¬(1:Nat)=3 by decide,show ¬(1:Nat)=4 by decide,ite_false,Equations.zero]

theorem varSucc (a y : M) : at2 varPR (pairN (lit 2) a) y=at2 varPR a y := by
  rw [varEval];unfold varStep';rw [chooseE,rowPK,condNZ (litNZ 2 (by decide))]
  simp only [eqIfE',rowPK,constE,litEqM,ite_true]
  rw [paramLookA _ _ _ _ (litNZ 2 (by decide))];rfl

theorem varBinary (k : Nat) (a b y : M) (hk : k=3 ∨ k=4) : at2 varPR (pairN (lit k) (pairN a b)) y=cond (at2 varPR a y) (at2 varPR b y) (S Z) := by
  rcases hk with rfl|rfl <;> rw [varEval] <;> unfold varStep' <;> rw [chooseE,rowPK,condNZ (litNZ _ (by decide))] <;>
    simp only [eqIfE',rowPK,constE,litEqM,show ¬(3:Nat)=2 by decide,show ¬(4:Nat)=2 by decide,show ¬(4:Nat)=3 by decide,ite_false,ite_true,orV,chooseE,constE] <;>
    rw [paramLookL _ _ _ _ _ (litNZ _ (by decide)),paramLookR _ _ _ _ _ (litNZ _ (by decide))] <;> rfl

theorem freeAtom (k : Nat) (a b y : M) (hk : k=0 ∨ k=1) : at2 freePR (pairN (lit k) (pairN a b)) y=cond (at2 varPR a y) (at2 varPR b y) (S Z) := by
  rcases hk with rfl|rfl <;> rw [freeEval] <;> unfold freeStep' <;> rw [chooseE,rowPK]
  · rw [show (lit 0:M)=Z from rfl,condZ]
    simp only [orV,chooseE,twoE,rowPL,rowPR,rowParam,constE];rfl
  · rw [condNZ (litNZ 1 (by decide))]
    simp only [eqIfE',rowPK,constE,litEqM,ite_true,orV,chooseE,twoE,rowPL,rowPR,rowParam];rfl

theorem freeImp (a b y : M) : at2 freePR (pairN (lit 3) (pairN a b)) y=cond (at2 freePR a y) (at2 freePR b y) (S Z) := by
  rw [freeEval];unfold freeStep';rw [chooseE,rowPK,condNZ (litNZ 3 (by decide))]
  simp only [eqIfE',rowPK,constE,litEqM,show ¬(3:Nat)=1 by decide,ite_false,ite_true,orV,chooseE]
  rw [paramLookL _ _ _ _ _ (litNZ 3 (by decide)),paramLookR _ _ _ _ _ (litNZ 3 (by decide))];rfl

theorem freeNeg (a y : M) : at2 freePR (pairN (lit 4) a) y=at2 freePR a y := by
  rw [freeEval];unfold freeStep';rw [chooseE,rowPK,condNZ (litNZ 4 (by decide))]
  simp only [eqIfE',rowPK,constE,litEqM,show ¬(4:Nat)=1 by decide,show ¬(4:Nat)=3 by decide,ite_false,ite_true]
  rw [paramLookA _ _ _ _ (litNZ 4 (by decide))];rfl

theorem freeAll (x a y : M) : at2 freePR (pairN (lit 5) (pairN x a)) y=if y=x then Z else at2 freePR a y := by
  rw [freeEval];unfold freeStep';rw [chooseE,rowPK,condNZ (litNZ 5 (by decide))]
  simp only [eqIfE',rowPK,constE,litEqM,show ¬(5:Nat)=1 by decide,show ¬(5:Nat)=3 by decide,show ¬(5:Nat)=4 by decide,ite_false,ite_true,rowParam,rowPL,Equations.zero]
  rw [paramLookR _ _ _ _ _ (litNZ 5 (by decide))];rfl

theorem safeAtom (k : Nat) (a b u : M) (hk : k=0 ∨ k=1) : at2 safePR (pairN (lit k) (pairN a b)) u=S Z := by
  rcases hk with rfl|rfl <;> rw [safeEval] <;> unfold safeStep' <;> rw [chooseE,rowPK]
  · rw [show (lit 0:M)=Z from rfl,condZ,constE];rfl
  · rw [condNZ (litNZ 1 (by decide))];simp only [eqIfE',rowPK,constE,litEqM,ite_true];rfl

theorem safeImp (a b u : M) : at2 safePR (pairN (lit 3) (pairN a b)) u=cond (at2 safePR a u) Z (at2 safePR b u) := by
  rw [safeEval];unfold safeStep';rw [chooseE,rowPK,condNZ (litNZ 3 (by decide))]
  simp only [eqIfE',rowPK,constE,litEqM,show ¬(3:Nat)=1 by decide,ite_false,ite_true,andV,chooseE,Equations.zero]
  rw [paramLookL _ _ _ _ _ (litNZ 3 (by decide)),paramLookR _ _ _ _ _ (litNZ 3 (by decide))];rfl

theorem safeNeg (a u : M) : at2 safePR (pairN (lit 4) a) u=at2 safePR a u := by
  rw [safeEval];unfold safeStep';rw [chooseE,rowPK,condNZ (litNZ 4 (by decide))]
  simp only [eqIfE',rowPK,constE,litEqM,show ¬(4:Nat)=1 by decide,show ¬(4:Nat)=3 by decide,ite_false,ite_true]
  rw [paramLookA _ _ _ _ (litNZ 4 (by decide))];rfl

theorem safeAll (x y a t : M) : at2 safePR (pairN (lit 5) (pairN y a)) (pairN x t)=
    if x=y then S Z else cond (cond (at2 varPR t y) (S Z) Z) Z (at2 safePR a (pairN x t)) := by
  rw [safeEval];unfold safeStep';rw [chooseE,rowPK,condNZ (litNZ 5 (by decide))]
  simp only [eqIfE',rowPK,constE,litEqM,show ¬(5:Nat)=1 by decide,show ¬(5:Nat)=3 by decide,show ¬(5:Nat)=4 by decide,ite_false,ite_true,rowPX,rowPL,andV,negV,chooseE,twoE,rowPT,Equations.zero]
  rw [paramLookR _ _ _ _ _ (litNZ 5 (by decide))];rfl

#print axioms varBinary
#print axioms freeAll
#print axioms safeAll
end PALogic.Spec.PA.NumericSyntax.Model
