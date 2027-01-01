import OrdinalAnalysisAdaptersPAClockReflection436.IdentityProofLeaf
import PRALogic.ModelAutomation.ParametricRow
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.Arithmetic
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Course Aperture.PRA.Packed.Course.ParamRow
open Aperture.Bridge Aperture.Code
open PALogic.Spec.PA.Signed.Identity
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable
/-- A single original raw quantifier-free arithmetic evaluator. 1=true,
2=false, 0=not admitted by this evaluator (including quantifiers).
The child truth values are computed by the shared parameterized course. -/
def truthNegCode {k:Nat}(s:PR k):PR k:=eqIf s (constant 1) (constant 2) (eqIf s (constant 2) (constant 1) .zero)
def truthImpCode {k:Nat}(a b:PR k):PR k:=chooseZero a .zero (chooseZero b .zero (eqIf a (constant 2) (constant 1) b))
def truthStep :PR 3:=
  eqIf pK .zero (eqIf (two atomTruthPR (.proj 1) pParam) (constant 1) (constant 1) (constant 2))
    (eqIf pK (constant 1) (eqIf (two atomTruthPR (.proj 1) pParam) (constant 1) (constant 1) (constant 2))
      (eqIf pK (constant 3) (truthImpCode (pLook pL) (pLook pR))
        (eqIf pK (constant 4) (truthNegCode (pLook pA)) .zero)))
def qfTruthPR:PR 2:=paramCoursePR truthStep
def qfTruth (a e:M):M:=at2 qfTruthPR a e

theorem truthNegEval {k:Nat}(s:PR k)(v:Fin k→M):eval (truthNegCode s) v=if eval s v=O then lit 2 else if eval s v=lit 2 then O else Z:=by
  unfold truthNegCode;simp only [eqIfE',constE,Equations.zero];rfl

theorem truthImpEval {k:Nat}(a b:PR k)(v:Fin k→M):eval (truthImpCode a b) v=
    if eval a v=Z then Z else if eval b v=Z then Z else if eval a v=lit 2 then O else eval b v:=by
  unfold truthImpCode
  simp only [chooseE,eqIfE',Equations.zero,constE]
  by_cases ha:eval a v=Z
  · rw [ha,condZ,ite_eq_left rfl]
  · rw [condNZ ha,ite_eq_right ha]
    by_cases hb:eval b v=Z
    · rw [hb,condZ,ite_eq_left rfl]
    · rw [condNZ hb,ite_eq_right hb];rfl

private theorem truthRow (a e:M):qfTruth a e=eval truthStep (pRow truthStep a e):=by unfold qfTruth qfTruthPR;rw [paramCourseExact];rfl
private theorem litNZ (n:Nat)(h:n≠0):(lit n:M)≠Z:=fun z=>h (litInjective n 0 z)
private theorem litNe (n m:Nat)(h:n≠m):(lit n:M)≠lit m:=fun z=>h (litInjective n m z)

theorem qfAtom (tag:Nat)(ht:tag=0∨tag=1)(a b e:M):qfTruth (pairN (lit tag) (pairN a b)) e=if atomTruth (pairN (lit tag) (pairN a b)) e then O else lit 2:=by
  rw [truthRow];unfold truthStep
  rcases ht with rfl|rfl
  · rw [eqIfE',rowPK,Equations.zero,show (lit 0:M)=Z from rfl,ite_eq_left rfl,eqIfE',twoE,Equations.proj,rowParam]
    simp only [constE]
    rfl
  · rw [eqIfE',rowPK,Equations.zero,ite_eq_right (litNZ 1 (by decide)),eqIfE',rowPK,constE,ite_eq_left rfl,eqIfE',twoE,Equations.proj,rowParam]
    simp only [constE]
    rfl

theorem qfImp (a b e:M):qfTruth (pairN (lit 3) (pairN a b)) e=
    if qfTruth a e=Z then Z else if qfTruth b e=Z then Z else if qfTruth a e=lit 2 then O else qfTruth b e:=by
  rw [truthRow];unfold truthStep
  rw [eqIfE',rowPK,Equations.zero,ite_eq_right (litNZ 3 (by decide)),eqIfE',rowPK,constE,ite_eq_right (litNe 3 1 (by decide)),eqIfE',rowPK,constE,ite_eq_left rfl,truthImpEval]
  rw [paramLookL _ _ _ _ _ (litNZ 3 (by decide)),paramLookR _ _ _ _ _ (litNZ 3 (by decide))]
  rfl

theorem qfNeg (a e:M):qfTruth (pairN (lit 4) a) e=if qfTruth a e=O then lit 2 else if qfTruth a e=lit 2 then O else Z:=by
  rw [truthRow];unfold truthStep
  rw [eqIfE',rowPK,Equations.zero,ite_eq_right (litNZ 4 (by decide)),eqIfE',rowPK,constE,ite_eq_right (litNe 4 1 (by decide)),eqIfE',rowPK,constE,ite_eq_right (litNe 4 3 (by decide)),eqIfE',rowPK,constE,ite_eq_left rfl,truthNegEval]
  rw [paramLookA _ _ _ _ (litNZ 4 (by decide))]
  rfl

theorem qfOther (k a e:M)(h0:k≠Z)(h1:k≠O)(h3:k≠lit 3)(h4:k≠lit 4):qfTruth (pairN k a) e=Z:=by
  rw [truthRow];unfold truthStep
  rw [eqIfE',rowPK,Equations.zero,ite_eq_right h0,eqIfE',rowPK,constE,ite_eq_right (show k≠lit 1 from h1),eqIfE',rowPK,constE,ite_eq_right h3,eqIfE',rowPK,constE,ite_eq_right h4,Equations.zero]
#print axioms qfAtom
#print axioms qfImp
#print axioms qfNeg
#print axioms qfOther
end PALogic.Spec.PA.Signed.Arithmetic
