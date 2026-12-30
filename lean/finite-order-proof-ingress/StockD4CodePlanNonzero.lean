import StockD4CodeBasic

/-! The nonzero Plan law depends only on the common checked Code header,
not on which independently verified instruction branches are admitted. -/
set_option autoImplicit false
set_option warningAsError true

namespace Aperture.PRA.StockD4CodePlanNonzero
open Bridge Code
open StockSponsor.PRA
open StockD4CodeHeader
open StockActualTable (rows result_at)

variable {M : Type} [Ops M] [Model M]

def checkedStep (body : PR 2) : PR 2 := pAnd StockD4CodeBasic.header body

def checkedOk (body : PR 2) : PR 2 := okPR (checkedStep body)

theorem plan_nz (body : PR 2) (w F : M) (h : at2 (checkedOk body) w F = O) :
    at1 planPR w ≠ Z := by
  have good := ((ok_eval (checkedStep body) w F).mp h).2
  rw [result_at] at good
  let v := push w (push (rows (checkedStep body) w) Fin.elim0)
  change eval (pAnd StockD4CodeBasic.header body) v = O at good
  have header := ((and_eval _ _ v).mp good).1
  change eval (pAnd _ (nz StockD4CodeBasic.p)) v = O at header
  have exactNZ := (nz_eval _ v).mp ((and_eval _ _ v).mp header).2
  have v0 : v 0 = w := rfl
  rw [plan_eval]
  simpa only [StockD4CodeBasic.p, StockD4CodeBasic.W, fieldE, Equations.proj, v0, plan] using exactNZ

theorem checked_basic (w F : M) (h : at2 StockD4CodeBasic.codeOk w F = O) :
    at1 planPR w ≠ Z :=
  plan_nz StockD4CodeBasic.body w F h

#print axioms plan_nz
#print axioms checked_basic
end Aperture.PRA.StockD4CodePlanNonzero
