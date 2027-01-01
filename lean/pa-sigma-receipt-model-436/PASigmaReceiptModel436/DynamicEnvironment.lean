import PASigmaReceiptModel436.SourceDerivation
import PRALogic.ModelAutomation.ParametricRow

set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Course Aperture.PRA.Packed.Course.ParamRow
open Aperture.PRA.Packed.WordIndex
open Aperture.Code Aperture.Bridge
open Aperture.Graded.ArrowFloor.Candidate Aperture.Graded.ArrowFloor.Model
open L2Logic.Arithmetized L2Logic.Arithmetized.Relation
open scoped Aperture.PRA.Packed
variable {M:Type} [Aperture.PRA.Ops M] [Aperture.PRA.Model M]

/-- Uniform environment update, now with a model-valued variable name.
The course key is the pair (variable index, remaining environment). -/
def dynamicSetStep : PR 3 :=
  let tailEnv:=tl pA
  let priorKey:=Aperture.Code.pair (one pred pK) tailEnv
  chooseZero pK (inc (Aperture.Code.pair pParam tailEnv))
    (inc (Aperture.Code.pair (hd pA) (pLook priorKey)))
def dynamicSetPR : PR 3 := .comp (paramCoursePR dynamicSetStep) (args2 (Aperture.Code.pair (.proj 0) (.proj 2)) (.proj 1))
abbrev setDyn (x v e:M) := at3 dynamicSetPR x v e

private theorem pairDecreases (x e:M) : pairN x (tail e)<ₚ pairN (S x) e := by
  have le : tail e≤ₚ e := tailLe e
  have le' : x⊕ₚ tail e≤ₚ x⊕ₚ e := leAddLeft _ le
  unfold pairN
  rw [addSucc,triS,addSucc]
  have h1 : tri (x⊕ₚ tail e)⊕ₚ tail e ≤ₚ tri (x⊕ₚ e)⊕ₚ tail e := leAddRight (triMono le') _
  have h2 : tri (x⊕ₚ e)⊕ₚ tail e ≤ₚ tri (x⊕ₚ e)⊕ₚ e := leAddLeft _ le
  have h3 : tri (x⊕ₚ e)⊕ₚ e ≤ₚ (tri (x⊕ₚ e)⊕ₚ (x⊕ₚ e))⊕ₚ e := leAddRight (leParts _ _) _
  exact leSucc (leTrans h1 (leTrans h2 h3))

theorem setDynCourse (x v e:M) : setDyn x v e=at2 (paramCoursePR dynamicSetStep) (pairN x e) v := by
  unfold setDyn dynamicSetPR at3
  rw [Equations.comp]
  have eq : (fun i:Fin 2=>Aperture.PRA.eval (args2 (Aperture.Code.pair (.proj (0:Fin 3)) (.proj 2)) (.proj 1) i) (push x (push v (push e Fin.elim0))))=push (pairN x e) (push v Fin.elim0) := by
    funext i;refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun k=>k.elim0) j) i <;> simp only [args2,Fin.cases_zero,Fin.cases_succ,pairE,Equations.proj] <;> rfl
  rw [eq];rfl

theorem setDynZero (v e:M) : setDyn Z v e=consN v (tail e) := by
  rw [setDynCourse,paramCourseExact]
  change Aperture.PRA.eval dynamicSetStep (pRow dynamicSetStep (pairN Z e) v)=_
  unfold dynamicSetStep
  rw [chooseE,rowPK,condZ,Aperture.PRA.incE,pairE,rowParam,tailE,rowPA]
  rfl

theorem setDynSucc (x v e:M) : setDyn (S x) v e=consN (head e) (setDyn x v (tail e)) := by
  rw [setDynCourse,paramCourseExact]
  change Aperture.PRA.eval dynamicSetStep (pRow dynamicSetStep (pairN (S x) e) v)=_
  change Aperture.PRA.eval (chooseZero pK (inc (Aperture.Code.pair pParam (tl pA))) (inc (Aperture.Code.pair (hd pA) (pLook (Aperture.Code.pair (one pred pK) (tl pA)))))) (pRow dynamicSetStep (pairN (S x) e) v)=_
  rw [chooseE,rowPK,condNZ (Equations.nz x),Aperture.PRA.incE,pairE,headE,rowPA]
  have keyEq : Aperture.PRA.eval (Aperture.Code.pair (one pred pK) (tl pA)) (pRow dynamicSetStep (pairN (S x) e) v)=pairN x (tail e) := by
    rw [pairE,oneE,rowPK,tailE,rowPA];change pairN (Aperture.PRA.P (S x)) (tail e)=_;rw [predS]
  rw [paramPrior dynamicSetStep (pairN (S x) e) v (Aperture.Code.pair (one pred pK) (tl pA))]
  · rw [keyEq,←setDynCourse];rfl
  · rw [keyEq];exact pairDecreases x e

/-- Literal universal equation for the uniform environment update. -/
def dynamicSetProperty : Relation 1 := .all (.all (.all (eqF
  (two wordGetDPR (.proj 0) (.comp dynamicSetPR (args3 (.proj 3) (.proj 2) (.proj 1))))
  (eqIf (.proj 0) (.proj 3) (.proj 2) (two wordGetDPR (.proj 0) (.proj 1))))))

theorem dynamicSetPropertyExact (B:Nat→M→Prop)(x:M) :
    modelHolds B dynamicSetProperty (fun _=>x)↔∀ v e i:M,at2 wordGetDPR i (setDyn x v e)=open Classical in if i=x then v else at2 wordGetDPR i e := by
  classical
  unfold dynamicSetProperty
  simp only [modelHolds,eqModel,twoE,Equations.comp,eqIfE',Equations.proj]
  apply forall_congr' fun v=>forall_congr' fun e=>forall_congr' fun i=>?_
  have eq : (fun j=>Aperture.PRA.eval (args3 (.proj (3:Fin 4)) (.proj 2) (.proj 1) j) (Fin.cases i (Fin.cases e (Fin.cases v (fun _=>x)))))=push x (push v (push e Fin.elim0)) := by
    funext j
    refine Fin.cases ?_ (fun k=>Fin.cases ?_ (fun l=>Fin.cases ?_ (fun z=>z.elim0) l) k) j <;> simp only [args3,args2,Fin.cases_zero,Fin.cases_succ,Equations.proj] <;> rfl
  rw [eq]
  change (at2 wordGetDPR i (setDyn x v e)=(if i=x then v else at2 wordGetDPR i e))↔_
  rfl

theorem dynamicSetExact (B:Nat→M→Prop)(ind:FullInduction B)(x v e i:M) :
    at2 wordGetDPR i (setDyn x v e)=open Classical in if i=x then v else at2 wordGetDPR i e := by
  classical
  have each : ∀ x,modelHolds B dynamicSetProperty (fun _=>x) := by
    apply ind.simple dynamicSetProperty
    · apply (dynamicSetPropertyExact B Z).mpr
      intro v e i
      rw [setDynZero]
      rcases casesZS i with rfl|⟨j,rfl⟩
      · rw [WordIndex.getZero,ite_eq_left rfl]
      · rw [WordIndex.getSucc,getTailM,ite_eq_right (Equations.nz j)]
    · intro x ih
      apply (dynamicSetPropertyExact B (S x)).mpr
      intro v e i
      rw [setDynSucc]
      rcases casesZS i with rfl|⟨j,rfl⟩
      · rw [WordIndex.getZero,getHeadM,ite_eq_right (Ne.symm (Equations.nz x))]
      · rw [WordIndex.getSucc,getTailM,(dynamicSetPropertyExact B x).mp ih v (tail e) j]
        by_cases h:j=x
        · rw [ite_eq_left h,ite_eq_left (congrArg S h)]
        · rw [ite_eq_right h,ite_eq_right fun q=>h (Equations.inj _ _ q)]
  exact (dynamicSetPropertyExact B x).mp (each x) v e i
#print axioms dynamicSetExact
end PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model

namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt
open _root_.PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open Aperture.Graded.ArrowFloor.Candidate Aperture.Graded.ArrowFloor.Model
open L2Logic.Arithmetized L2Logic.Arithmetized.Relation
open PAProofReplay.L2Logic.ACA0.ArithmeticHenkin
/-- The uniform update equation is an actual PA theorem over its exact
literal PR symbols, including arbitrary nonstandard variable indices. -/
theorem dynamicSetDerives : PALogic.Spec.PA.Derives (L2Logic.PAOnly.erase ((Relation.all dynamicSetProperty).compile Fin.elim0)) := by
  apply L2Logic.PAOnly.diagramComplete
  intro s
  let Dg:=s.diagram
  letI : Aperture.PRA.Ops (Number Dg):=numberOps Dg
  letI : Aperture.PRA.Model (Number Dg):=numberModel Dg
  have hz:=(ZValue Dg).symm
  have hs:=fun t=>(succValue Dg t).symm
  apply (relationTruth Dg hz hs (.all dynamicSetProperty) Fin.elim0).mpr
  intro x
  have eq: (Fin.cases x (fun i:Fin 0=>mkNumber Dg (Fin.elim0 i)))=(fun _=>x):=by funext i;exact Fin.cases rfl (fun j=>j.elim0) i
  rw [eq]
  exact (dynamicSetPropertyExact (predicateAssignment Dg) x).mpr (fun v e i=>dynamicSetExact (predicateAssignment Dg) (fullInduction Dg hz hs) x v e i)
#print axioms dynamicSetDerives
end PALogic.Spec.PA.NumericSyntax.SigmaReceipt
