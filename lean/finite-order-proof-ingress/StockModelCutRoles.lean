import StockPRAActualTable
import StockModelReturnSym

/-! Canonical authored Cut pivot roles. Unlike the dynamic raw fork role,
StockLazyShellLocal.edgeRole stamps parent path ++ [arm] and uses SUM
of row widths plus one each, not max width. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockModelCutRoles
open Bridge Code
open StockWordFields (field_model push_model nth)
open StockRawAppend (appPR app app_exact)
open StockIndexedUnifiedPRArithmetic (field)
open StockIndexedUnifiedPRRawRoles (lenPR repeatPR)
open StockIndexedUnifiedPRPaintThin (node2)
open StockStackScore (withTwo node2_model)
open StockActualTable (rows result result_at prior_exact)
open StockIndexedUnifiedPRTable (appendPR priorPR)
variable {M : Type} [Ops M] [Model M]

def massStep : PR 2 :=
  let w := PR.proj 0
  let h := one first (one pred w)
  let t := one second (one pred w)
  let m := one lenPR (field (field h 1) 2)
  chooseZero w .zero (inc (Aperture.Code.add m (priorPR w t (.proj 1))))

def frameMassPR : PR 1 := appendPR massStep

theorem mass_zero : at1 frameMassPR (Z : M) = Z := by
  change result massStep Z = Z
  rw [result_at]
  unfold at2 massStep
  rw [chooseE,Equations.proj]
  change cond Z _ _ = Z
  rw [condZ,Equations.zero]

theorem mass_cons (row F : M) :
    at1 frameMassPR (consN row F) =
      S ((at1 lenPR (StockWordFields.nth (StockWordFields.nth row 1) 2)) ⊕ₚ at1 frameMassPR F) := by
  let w := consN row F
  let v := push w (push (rows massStep w) Fin.elim0)
  have v0 : v 0 = w := rfl
  have v1 : v 1 = rows massStep w := rfl
  have h : eval (one first (one pred (.proj 0))) v = row := by
    rw [oneE,oneE,Equations.proj,v0]
    exact headCons _ _
  have t : eval (one second (one pred (.proj 0))) v = F := by
    rw [oneE,oneE,Equations.proj,v0]
    exact tailCons _ _
  have u : eval (priorPR (.proj 0) (one second (one pred (.proj 0))) (.proj 1)) v =
      at1 frameMassPR F := by
    have can : eval (.proj 1) v = rows massStep (eval (.proj 0) v) := by
      rw [Equations.proj,Equations.proj,v0,v1]
    have before : S (eval (one second (one pred (.proj 0))) v) ≤ₚ eval (.proj 0) v := by
      rw [t,Equations.proj,v0]; exact consGrows _ _
    rw [prior_exact massStep _ _ _ v can before,t]
    rfl
  change result massStep w = _
  rw [result_at]
  change eval massStep v = _
  unfold massStep
  rw [chooseE,Equations.proj,v0,condNZ (show w ≠ Z from Equations.nz _),incE,addE,u,oneE,
    field_model,field_model,h]

def edgePR : PR 3 :=
  let F := PR.proj 0
  let p := PR.proj 1
  let arm := PR.proj 2
  node2 16 (two appPR p (StockIndexedUnifiedPRPaint.pushPR arm .zero))
    (two repeatPR (one frameMassPR F) arm)

theorem edge (F p arm : M) :
    at3 edgePR F p arm =
      withTwo 16 (app p (consN arm Z)) (at2 repeatPR (at1 frameMassPR F) arm) := by
  let v := push F (push p (push arm Fin.elim0))
  have v0 : v 0 = F := rfl
  have v1 : v 1 = p := rfl
  have v2 : v 2 = arm := rfl
  change eval edgePR v = _
  unfold edgePR
  rw [node2_model,twoE,twoE,push_model,Equations.proj,Equations.proj,v1,v2,Equations.zero,
    oneE,Equations.proj,v0]
  change withTwo 16 (at2 appPR p (consN arm Z)) _ = _
  rw [app_exact]

#print axioms mass_cons
#print axioms edge
end Aperture.PRA.StockModelCutRoles

