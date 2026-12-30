import StockModelCutRootRoutes
import StockModelSourceAdmission
import StockLegacyInitGate

/-! Canonical admitted raw root provides actual antecedent length zero
and succedent length one to the old Cut rotation compiler. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockModelCutRootSequent
open Bridge Code
open StockModelCutRootRoutes (ant suc)
open StockModelCutFirstCall (sceneRaw src)
open StockIndexedUnifiedPRArithmetic (field)
open StockIndexedUnifiedPRRawRoles (lenPR)
open StockWordFields (nth field_model push_model)
open StockModelSourceAdmission (accepted_inference)
open StockSponsorOriginalRawProof (goalPR provesPR)
open StockOriginalLaunchIngress (root)
open StockActualTable (length_zero length_cons)
variable {M : Type} [Ops M] [Model M]

def qRaw : PR 1 := one Code.second (one Code.second (one (one sceneRaw src) (one Code.second src)))

theorem ant_syntax : ant = one lenPR (field qRaw 0) := rfl
theorem suc_syntax : suc = one lenPR (field qRaw 1) := rfl

theorem q_model (l r p c b : M) :
    at1 qRaw (pairN (pairN l r) (pairN p (pairN c b))) =
      at1 StockSponsor.Static.Occurrence.inferAt.out.pr (pairN p (pairN c b)) := by
  let w := pairN p (pairN c b)
  let x := pairN (pairN l r) w
  let v := push x Fin.elim0
  have v0 : v 0 = x := rfl
  change eval qRaw v = _
  unfold qRaw src
  simp only [oneE,Equations.proj,v0,gE]
  have ex : G x = w := sndPair _ _
  rw [ex]
  have cx : at1 (one sceneRaw (.proj 0)) w = at1 sceneRaw w := by
    unfold at1
    rw [oneE,Equations.proj]
    rfl
  rw [cx]
  unfold sceneRaw at1
  rw [pairE,pairE,sndPair,sndPair]

theorem infer_model (p c b : M) :
    at1 StockSponsor.Static.Occurrence.inferAt.out.pr (pairN p (pairN c b)) =
      at1 StockIndexedSourcePRInferRoot.wholeInfer (consN c (consN p Z)) := by
  let w := pairN p (pairN c b)
  let v := push w Fin.elim0
  have v0 : v 0 = w := rfl
  change eval (one StockIndexedSourcePRInferRoot.wholeInfer (consCode (one first (one Code.second src))
    (consCode (one first src) (constant 0)))) v = _
  unfold consCode src
  simp only [oneE,incE,pairE,Equations.proj,v0,fE,gE,StockSponsor.PRA.lit_zero,constE]
  change at1 StockIndexedSourcePRInferRoot.wholeInfer
    (consN (F (G w)) (consN (F w) Z)) = _
  unfold w
  rw [sndPair,fstPair,fstPair]

theorem goal_model (p : M) :
    at1 goalPR p = S (consN Z
      (consN (consN (at1 StockSponsorOriginalRawProof.equation p) Z) Z)) := by
  let v := push p Fin.elim0
  change eval goalPR v = _
  unfold goalPR StockSponsorOriginalRawProof.packed
  simp [StockSponsorOriginalRawProof.packed,incE,push_model,Equations.zero]
  rfl

theorem root_q (l r p : M) (ok : at1 provesPR p = O) :
    at1 qRaw (pairN (pairN l r) (pairN p (pairN (StockWordFields.nth (root p) 0) Z))) =
      consN Z (consN (consN (at1 StockSponsorOriginalRawProof.equation p) Z) Z) := by
  rw [q_model,infer_model]
  have head : StockWordFields.nth (root p) 0 = StockOriginalLaunchIngress.emptyCtx (StockOriginalLaunchIngress.width p) :=
    headCons _ _
  rw [head]
  change at1 StockIndexedSourcePRInferRoot.wholeInfer (root p) = _
  have h := (accepted_inference p ok).1
  rw [goal_model] at h
  exact Equations.inj _ _ h

theorem root_dims (l r p : M) (ok : at1 provesPR p = O) :
    let x := pairN (pairN l r) (pairN p (pairN (StockWordFields.nth (root p) 0) Z))
    at1 ant x = Z ∧ at1 suc x = O := by
  let x := pairN (pairN l r) (pairN p (pairN (StockWordFields.nth (root p) 0) Z))
  let v := push x Fin.elim0
  have q : eval qRaw v = consN Z (consN (consN (at1 StockSponsorOriginalRawProof.equation p) Z) Z) :=
    root_q l r p ok
  constructor
  · change eval ant v = _
    rw [ant_syntax,oneE,field_model,q]
    change at1 lenPR (head (consN Z _)) = _
    rw [headCons,length_zero]
  · change eval suc v = _
    rw [suc_syntax,oneE,field_model,q]
    change at1 lenPR (head (tail (consN Z (consN (consN (at1 StockSponsorOriginalRawProof.equation p) Z) Z)))) = _
    rw [tailCons,headCons,length_cons,length_zero]
    rfl

#print axioms root_dims
end Aperture.PRA.StockModelCutRootSequent
