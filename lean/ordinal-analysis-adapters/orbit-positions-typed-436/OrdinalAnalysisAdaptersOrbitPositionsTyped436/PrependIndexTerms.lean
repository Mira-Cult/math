import OrdinalAnalysisAdaptersOrbitPositionsTyped436.IndexRecord
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.ParametricFunctionTerms
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes OrderPotential OrderFormation OrderGradedTyping
open NativeLongAsk.ParametricPR.Typed (VTy CTy cn compile maskFn cmpFn)
open NativeLongAsk.ParametricPR (Expr)
open NativeLongAsk.ParametricPR.Ops
open Aperture.Batch (encode)
variable {g : Nat} {Δ : List Kind} {Γ : List Ty}

/-- Fixed iteration ABI: original bottom=1, original top=0. New
bottom is the raw greatest label, swapped with raw new bottom. -/
def prependBottom : Nat := encode 1 0

def shiftExpr : Expr 1 := one NativeLongAsk.ParametricPR.General.prependSwap
  (NativeLongAsk.ParametricPR.Ops.eqIf (.proj 0) (constant 1) (constant (encode 0 1)) (NativeLongAsk.ParametricPR.Ops.pair (constant 1) (.proj 0)))
def unshiftExpr : Expr 1 :=
  let p : Expr 1 := one NativeLongAsk.ParametricPR.General.prependSwap (.proj 0)
  chooseZero (one first p) (constant 1) (one second p)

def shiftNumeral (x : Tm g Δ Γ CN) : Tm g Δ Γ CN :=
  compile shiftExpr (Tm.lam (cnGraded _ _) (cn 0))
    (Tm.lam (cnGraded _ _) (Tm.lam (cnGraded _ _) (cn 0))) (fun _ => x)
def unshiftNumeral (x : Tm g Δ Γ CN) : Tm g Δ Γ CN :=
  compile unshiftExpr (Tm.lam (cnGraded _ _) (cn 0))
    (Tm.lam (cnGraded _ _) (Tm.lam (cnGraded _ _) (cn 0))) (fun _ => x)

/-- A pure J fold for the exact normalized shift. The leaf becomes a
successor immediately above the fresh bottom, whereas every old nonleaf
retains its constructor. The limit cover translates the requested tag
back to the old alphabet, sending both new low labels to old bottom. -/
def prependDecoration (t : Tm g Δ Γ J) : Tm g Δ Γ J := by
  have n := cnGraded g Δ
  have j := JG g Δ
  let z : Tm g Δ Γ (.arr CN J) := Tm.lam n
    (jSucc (shiftNumeral (Tm.var 0 rfl n)) (jLeaf (cn prependBottom)))
  let s : Tm g Δ Γ (arrows [CN,J] J) := Tm.lam n (Tm.lam j
    (jSucc (shiftNumeral (Tm.var 1 rfl n)) (Tm.var 0 rfl j)))
  let lim : Tm g Δ Γ (arrows [CN,.arr CN CN,.arr CN J] J) := by
    let K := Ty.arr CN CN
    let F := Ty.arr CN J
    have hk : Graded g Δ K .star := .arr n n
    have hf : Graded g Δ F .star := .arr n j
    let C := F::K::CN::Γ
    let a : Tm g Δ C CN := Tm.var 2 rfl n
    let k : Tm g Δ C K := Tm.var 1 rfl hk
    let cs : Tm g Δ C F := Tm.var 0 rfl hf
    let cover := Tm.lam n ((k.weak CN).app (unshiftNumeral (Tm.var 0 rfl n)))
    exact Tm.lam n (Tm.lam hk (Tm.lam hf (jLimit (shiftNumeral a) cover cs)))
  exact jFold t j (.cons z (.cons s (.cons lim .nil)))

/-- Concrete proper-index addition of one for the normalized G orbit. -/
def prependOneView (v : IndexView g Δ Γ) : IndexView g Δ Γ := by
  let mask := maskFn (NativeLongAsk.ParametricPR.General.prependTopValid .mask 1) v.mask v.cmp
  let cmp := cmpFn (NativeLongAsk.ParametricPR.General.prependTopCmp .cmp .mask 1) v.mask v.cmp
  let lookup : Tm g Δ Γ IndexFn := by
    let i : Tm g Δ (CN::Γ) CN := Tm.var 0 rfl (cnGraded _ _)
    let orig := (v.lookup.weak CN).app (unshiftNumeral i)
    exact Tm.lam (cnGraded _ _) (chooseNumeral ((mask.weak CN).app i) (jLeaf (cn prependBottom))
      (chooseNumeral (numericEqualZero i (cn prependBottom)) (jLeaf i) (prependDecoration orig) (JG _ _)) (JG _ _))
  exact ⟨cn prependBottom,cn 0,mask,cmp,lookup⟩

def prependOneTerm (v : Tm g Δ Γ IndexTy) : Tm g Δ Γ IndexTy :=
  (prependOneView (IndexView.unpack v)).pack

def prependOneFn : Tm g Δ Γ (.arr IndexTy IndexTy) := Tm.lam (indexTyG _ _)
  (prependOneTerm (Tm.var 0 rfl (indexTyG _ _)))

#print axioms prependDecoration
#print axioms prependOneView
#print axioms prependOneTerm
#print axioms prependOneFn
end NativeLongAsk.IterativeCollapseTerms
