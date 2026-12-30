import StockPRARawFrameRun

set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockModelFillUse
open Bridge Code
open StockStackGo (lit_eq)
open StockStackScore (work withTwo single node2_model forkMass)
open StockWordFields (field_model match_model push_model const_model tail_model)
open StockRawFrameGo (attach)
open StockRawAppend (app app_zero app_cons)
open StockRawFrameRun (meter fill_framed)
open StockSponsor.Number (tick fillPR)
open StockFillFrozen (exact_at)
open StockIndexedUnifiedPRArithmetic (field)
open StockIndexedUnifiedPRScaffold (tailPR)
open StockWorkWeight (twice twiceS twice_add twice_mono)
variable {M : Type} [Ops M] [Model M]

def e (t : M) := push t Fin.elim0
def rawQ : PR 1 := one first (.proj 0)
def rawW : PR 1 := field rawQ 0
def rawR : PR 1 := one tailPR rawQ
def rawD : PR 1 := one second (.proj 0)

theorem rawQ_at (w r d : M) : eval rawQ (e (pairN (consN w r) d)) = consN w r := by
  rw [rawQ,oneE,Equations.proj]
  change F (pairN (consN w r) d) = _
  rw [fstPair]

theorem rawW_at (w r d : M) : eval rawW (e (pairN (consN w r) d)) = w := by
  rw [rawW,field_model,rawQ_at]
  exact headCons w r

theorem rawR_at (w r d : M) : eval rawR (e (pairN (consN w r) d)) = r := by
  rw [rawR,oneE,rawQ_at,tail_model,tailCons]

theorem rawD_at (w r d : M) : eval rawD (e (pairN (consN w r) d)) = d := by
  rw [rawD,oneE,Equations.proj]
  change G (pairN (consN w r) d) = _
  rw [sndPair]

theorem tick_at (w r d : M) :
    at1 tick (pairN (consN w r) d) =
      eval (StockSponsor.Number.act rawW rawR rawD) (e (pairN (consN w r) d)) := by
  change eval tick (e (pairN (consN w r) d)) = _
  change eval (chooseZero rawQ (.proj 0) (StockSponsor.Number.act rawW rawR rawD)) _ = _
  have nz : consN w r ≠ Z := Equations.nz _
  rw [chooseE,rawQ_at,condNZ nz]

theorem tick_use (a b g : M) :
    at1 tick (StockFillFrozen.start (withTwo 9 a b) g) =
      pairN (consN (work a g) (consN (work b g) (consN (single 6) Z))) Z := by
  unfold StockFillFrozen.start
  rw [tick_at,StockSponsor.Number.act,match_model,rawW_at]
  have f : StockWordFields.nth (work (withTwo 9 a b) g) 0 = (lit 0 : M) := by
    simp [work,withTwo,StockWordFields.nth,StockWordFields.tailN,headCons]
  rw [f,ite_eq_left rfl]
  let v := e (pairN (consN (work (withTwo 9 a b) g) Z) Z)
  have x : eval (field rawW 1) v = withTwo 9 a b := by
    unfold v
    simp [field_model,rawW_at,work,withTwo,StockWordFields.nth,StockWordFields.tailN,headCons,tailCons]
  have y : eval (field rawW 2) v = g := by
    unfold v
    simp [field_model,rawW_at,work,withTwo,StockWordFields.nth,StockWordFields.tailN,headCons,tailCons]
  have d : eval rawD v = Z := rawD_at _ _ _
  have rr : eval rawR v = Z := rawR_at _ _ _
  have op : StockWordFields.nth (withTwo 9 a b) 0 = (lit 9 : M) := by
    simp [withTwo,StockWordFields.nth,StockWordFields.tailN,headCons]
  have l : StockWordFields.nth (withTwo 9 a b) 1 = a := by
    simp [withTwo,StockWordFields.nth,StockWordFields.tailN,headCons,tailCons]
  have r : StockWordFields.nth (withTwo 9 a b) 2 = b := by
    simp [withTwo,StockWordFields.nth,StockWordFields.tailN,headCons,tailCons]
  change eval (StockSponsor.Number.go (field rawW 1) (field rawW 2) rawR rawD) v = _
  unfold StockSponsor.Number.go
  simp only [match_model,field_model,x,op,lit_eq,ite_true]
  rw [ite_eq_right (by decide : ¬ ((9 : Nat) = 0))]
  rw [ite_eq_right (by decide : ¬ ((9 : Nat) = 1))]
  rw [ite_eq_right (by decide : ¬ ((9 : Nat) = 2))]
  rw [ite_eq_right (by decide : ¬ ((9 : Nat) = 3))]
  rw [ite_eq_right (by decide : ¬ ((9 : Nat) = 4))]
  rw [ite_eq_right (by decide : ¬ ((9 : Nat) = 5))]
  rw [ite_eq_right (by decide : ¬ ((9 : Nat) = 6))]
  rw [ite_eq_right (by decide : ¬ ((9 : Nat) = 7))]
  rw [ite_eq_right (by decide : ¬ ((9 : Nat) = 8))]
  simp only [pairE,push_model,node2_model,const_model,field_model,x,l,r,rr,d,y,Equations.zero]
  rfl

theorem assemble_use (x y : M) :
    at1 tick (pairN (consN (single 6) Z) (consN y (consN x Z))) =
      pairN Z (consN (withTwo 3 x y) Z) := by
  rw [tick_at]
  let d := consN y (consN x Z)
  let v := e (pairN (consN (single 6) Z) d)
  change eval (StockSponsor.Number.act rawW rawR rawD) v = _
  have h : StockWordFields.nth (eval rawW v) 0 = (lit 6 : M) := by
    unfold v
    rw [rawW_at]
    simp [single,StockWordFields.nth,StockWordFields.tailN,headCons]
  unfold StockSponsor.Number.act
  simp only [match_model,h,lit_eq,ite_true]
  rw [ite_eq_right (by decide : ¬ ((6 : Nat) = 0))]
  rw [ite_eq_right (by decide : ¬ ((6 : Nat) = 1))]
  rw [ite_eq_right (by decide : ¬ ((6 : Nat) = 2))]
  rw [ite_eq_right (by decide : ¬ ((6 : Nat) = 3))]
  rw [ite_eq_right (by decide : ¬ ((6 : Nat) = 4))]
  rw [ite_eq_right (by decide : ¬ ((6 : Nat) = 5))]
  unfold v d
  simp only [pairE,push_model,node2_model,field_model,rawR_at,rawD_at,oneE,tail_model,tailCons,
    StockWordFields.nth,StockWordFields.tailN,headCons]

theorem use_bound (a b i j : M) (hi : i ≤ₚ twice a) (hj : j ≤ₚ twice b) :
    S (S (i ⊕ₚ j)) ≤ₚ twice (withTwo 9 a b) := by
  have both : i ⊕ₚ j ≤ₚ twice (a ⊕ₚ b) := by
    rw [← twice_add]
    exact leTrans (leAddRight hi _) (leAddLeft _ hj)
  have tag : StockWordFields.nth (withTwo 9 a b) 0 = (lit (7+2) : M) := by
    simp [withTwo,StockWordFields.nth,StockWordFields.tailN,headCons]
  have gap := forkMass (withTwo 9 a b) 7 tag
  have l : StockWordFields.nth (withTwo 9 a b) 1 = a := by
    simp [withTwo,StockWordFields.nth,StockWordFields.tailN,headCons,tailCons]
  have r : StockWordFields.nth (withTwo 9 a b) 2 = b := by
    simp [withTwo,StockWordFields.nth,StockWordFields.tailN,headCons,tailCons]
  rw [l,r] at gap
  have q := twice_mono gap
  rw [twiceS,twiceS] at q
  exact leTrans (leSucc (leSucc both)) (leTrans (leStep _) (leTrans (leStep _) q))

theorem fill_use (a b g : M) (na : a ≠ Z) (nb : b ≠ Z) :
    at2 fillPR (withTwo 9 a b) g =
      withTwo 3 (at2 fillPR a g) (at2 fillPR b g) := by
  let i := G (meter (StockFillFrozen.start a g) (a ⊕ₚ a))
  let j := G (meter (StockFillFrozen.start b g) (b ⊕ₚ b))
  let A := at2 fillPR a g
  let B := at2 fillPR b g
  let r : M := consN (single 6) Z
  have x := fill_framed a g (consN (work b g) r) Z na
  have y := fill_framed b g r (consN A Z) nb
  have a0 : attach (StockFillFrozen.start a g) (consN (work b g) r) Z =
      pairN (consN (work a g) (consN (work b g) r)) Z := by
    rw [attach,StockFillFrozen.start,fstPair,sndPair,app_cons,app_zero,app_zero]
  have b0 : attach (StockFillFrozen.start b g) r (consN A Z) =
      pairN (consN (work b g) r) (consN A Z) := by
    rw [attach,StockFillFrozen.start,fstPair,sndPair,app_cons,app_zero,app_zero]
  have ax := x.2
  have bys := y.2
  rw [a0] at ax
  rw [b0] at bys
  have e : run tick (S (S (i ⊕ₚ j))) (StockFillFrozen.start (withTwo 9 a b) g) =
      pairN Z (consN (withTwo 3 A B) Z) := by
    rw [runS,show S (i ⊕ₚ j) = O ⊕ₚ (i ⊕ₚ j) from (by rw [O,addSucc,addZero]),
      runPlus,runPlus,O,runS,runZ,tick_use]
    change at1 tick (run tick j (run tick i (pairN (consN (work a g) (consN (work b g) r)) Z))) = _
    rw [ax,bys]
    exact assemble_use _ _
  have h := exact_at (withTwo 9 a b) g (S (S (i ⊕ₚ j))) (consN (withTwo 3 A B) Z) e
    (use_bound a b i j x.1 y.1)
  rw [h,headCons]

#print axioms fill_use
end Aperture.PRA.StockModelFillUse
