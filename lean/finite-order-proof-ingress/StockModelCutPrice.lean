import StockLocalPayment
import StockModelReturnSym

/-! Independently recomputed principal Cut prices in an arbitrary
PRA model. This is exact Plan.fill for reserve(push(fn L,R)), not a
successor price defined by withdrawing from the old wallet. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockModelCutPrice
open Bridge Code
open StockStackScore (withOne withTwo work single node1_model node2_model)
open StockModelFillUse (e rawW rawR rawD tick_at rawW_at rawR_at rawD_at)
open StockModelFillInspect (raw_job initArgs init_plan init_env init_work init_data)
open StockModelReturnSym (caseAt)
open StockWordFields (match_model field_model push_model tail_model const_model)
open StockRawFrameGo (attach)
open StockRawFrameRun (meter fill_framed)
open StockRawAppend (app_zero app_cons)
open StockSponsor.Number (go act tick fillPR nextPR)
open StockSponsor.PRA (withdrawM_one)
open StockFillFrozen (exact_at)
open StockWorkWeight (twice twiceS twice_mono)
open StockIndexedUnifiedPRArithmetic (field)
open StockNextRows (withTwo_fields)
open StockLocalPayment (Window)
variable {M : Type} [Ops M] [Model M]

def fnArg (L : M) := withOne 3 L
def fnVal (L g : M) := withTwo 2 L g
def pushPlan (L R : M) := withTwo 10 (fnArg L) R
def reservePlan (P : M) := withOne 7 P
def bindWork (R g : M) := withTwo 7 R g

theorem job (p g r d : M) :
    let v := e (pairN (consN (work p g) r) d)
    at1 tick (pairN (consN (work p g) r) d) =
      eval (go (field rawW 1) (field rawW 2) rawR rawD) v := by
  rw [tick_at,act,match_model,rawW_at]
  have f : StockWordFields.nth (work p g) 0 = (lit 0 : M) := by
    simp [work,withTwo,StockWordFields.nth,StockWordFields.tailN,headCons]
  rw [f,ite_eq_left rfl]

theorem fn_tick (L g r d : M) :
    at1 tick (pairN (consN (work (fnArg L) g) r) d) =
      pairN r (consN (fnVal L g) d) := by
  rw [job]
  let v := e (pairN (consN (work (fnArg L) g) r) d)
  change eval (go (field rawW 1) (field rawW 2) rawR rawD) v = _
  have a : eval (field rawW 1) v = fnArg L := by
    unfold v
    rw [field_model,rawW_at]
    exact (withTwo_fields _ _ _).2.1
  have b : eval (field rawW 2) v = g := by
    unfold v
    rw [field_model,rawW_at]
    exact (withTwo_fields _ _ _).2.2
  have t : StockWordFields.nth (eval (field rawW 1) v) 0 = lit 3 := by
    rw [a]
    exact headCons _ _
  have q : eval (field (field rawW 1) 1) v = L := by
    rw [field_model,a]
    simp [fnArg,withOne,StockWordFields.nth,StockWordFields.tailN,headCons,tailCons]
  unfold go
  simp (config := {decide := true}) only [caseAt _ _ _ _ _ _ t,ite_true,ite_false]
  rw [pairE,push_model,node2_model,q,b]
  unfold v
  rw [rawR_at,rawD_at]
  rfl

theorem push_tick (L R g : M) :
    at1 tick (StockFillFrozen.start (pushPlan L R) g) =
      pairN (consN (work (fnArg L) g) (consN (bindWork R g) Z)) Z := by
  rw [raw_job]
  let v := initArgs (pushPlan L R) g
  have t : StockWordFields.nth (eval (field rawW 1) v) 0 = lit 10 := by
    rw [init_plan]
    exact (withTwo_fields _ _ _).1
  have a : eval (field (field rawW 1) 1) v = fnArg L := by
    rw [field_model,init_plan]
    exact (withTwo_fields _ _ _).2.1
  have b : eval (field (field rawW 1) 2) v = R := by
    rw [field_model,init_plan]
    exact (withTwo_fields _ _ _).2.2
  change eval (go (field rawW 1) (field rawW 2) rawR rawD) v = _
  unfold go
  simp (config := {decide := true}) only [caseAt _ _ _ _ _ _ t,ite_true,ite_false]
  rw [pairE,push_model,push_model,node2_model,node2_model,a,b,init_env,init_work,init_data]
  rfl

theorem bind_tick (R g x : M) :
    at1 tick (pairN (consN (bindWork R g) Z) (consN x Z)) =
      StockFillFrozen.start R (consN x g) := by
  rw [tick_at]
  let v := e (pairN (consN (bindWork R g) Z) (consN x Z))
  change eval (act rawW rawR rawD) v = _
  have h : StockWordFields.nth (eval rawW v) 0 = (lit 7 : M) := by
    unfold v
    rw [rawW_at]
    exact (withTwo_fields _ _ _).1
  unfold act
  simp (config := {decide := true}) only [caseAt _ _ _ _ _ _ h,ite_false]
  unfold v
  simp only [pairE,push_model,node2_model,field_model,rawW_at,rawR_at,rawD_at,oneE,tail_model,tailCons,
    StockWordFields.nth,StockWordFields.tailN,headCons]
  simp [bindWork,withTwo,headCons,tailCons,StockFillFrozen.start,work]

theorem fill_push (L R g : M) (rN : R ≠ Z) :
    at2 fillPR (pushPlan L R) g = at2 fillPR R (consN (fnVal L g) g) := by
  let newG := consN (fnVal L g) g
  let i := G (meter (StockFillFrozen.start R newG) (R ⊕ₚ R))
  have fr := fill_framed R newG Z Z rN
  have e : attach (StockFillFrozen.start R newG) Z Z = StockFillFrozen.start R newG := by
    rw [attach,StockFillFrozen.start,fstPair,sndPair,app_cons,app_zero]
  have f := fr.2
  rw [e] at f
  have f1 : run tick (lit 3) (StockFillFrozen.start (pushPlan L R) g) = StockFillFrozen.start R newG := by
    change run tick (S (S (S Z))) _ = _
    rw [runS,runS,runS,runZ,push_tick,fn_tick,bind_tick]
  have run_ : run tick ((lit 3) ⊕ₚ i) (StockFillFrozen.start (pushPlan L R) g) =
      pairN Z (consN (at2 fillPR R newG) Z) := by
    rw [runPlus,f1]
    exact f
  have lo : S (S R) ≤ₚ pushPlan L R := by
    change S (S R) ≤ₚ consN _ (consN _ (consN R Z))
    have h : S R ≤ₚ consN R Z := leSucc (leTrans (leParts R Z) (StockPairRaw.pair_large R Z))
    exact leTrans (leSucc h) (leTrans (consGrows _ _) (leTrans (leStep _) (consGrows _ _)))
  have b := twice_mono lo
  rw [twiceS,twiceS] at b
  have iB : i ≤ₚ twice R := fr.1
  have bound : (lit 3) ⊕ₚ i ≤ₚ twice (pushPlan L R) := by
    have hx : (lit 3) ⊕ₚ i = S (S (S i)) := by
      change S (S (S Z)) ⊕ₚ i = _
      rw [addSucc,addSucc,addSucc,addZero]
    rw [hx]
    exact leTrans (leSucc (leSucc (leSucc iB))) (leTrans (leStep _) b)
  rw [exact_at _ _ _ _ run_ bound,headCons]

theorem cap_tick (b g : M) :
    at1 tick (StockFillFrozen.start (reservePlan b) g) =
      pairN (consN (work b g) (consN (single 4) Z)) Z := by
  rw [raw_job]
  let v := initArgs (reservePlan b) g
  have t : StockWordFields.nth (eval (field rawW 1) v) 0 = lit 7 := by
    rw [init_plan]
    exact headCons _ _
  have a : eval (field (field rawW 1) 1) v = b := by
    rw [field_model,init_plan]
    simp [reservePlan,withOne,StockWordFields.nth,StockWordFields.tailN,headCons,tailCons]
  change eval (go (field rawW 1) (field rawW 2) rawR rawD) v = _
  unfold go
  simp (config := {decide := true}) only [caseAt _ _ _ _ _ _ t,ite_true,ite_false]
  rw [pairE,push_model,push_model,node2_model,a,init_env,init_work,init_data,push_model,const_model,
    Equations.zero]
  rfl

theorem cap_link (x : M) :
    at1 tick (pairN (consN (single 4) Z) (consN x Z)) =
      pairN Z (consN (withOne 1 x) Z) := by
  rw [tick_at]
  let v := e (pairN (consN (single 4) Z) (consN x Z))
  change eval (act rawW rawR rawD) v = _
  have h : StockWordFields.nth (eval rawW v) 0 = (lit 4 : M) := by
    unfold v
    rw [rawW_at]
    exact headCons _ _
  unfold act
  simp (config := {decide := true}) only [caseAt _ _ _ _ _ _ h,ite_true,ite_false]
  unfold v
  simp only [pairE,push_model,StockIndexedUnifiedPRArithmetic.unary,const_model,field_model,
    rawR_at,rawD_at,oneE,tail_model,tailCons,StockWordFields.nth,StockWordFields.tailN,headCons,Equations.zero]
  rfl

theorem fill_cap (P g : M) (nz : P ≠ Z) :
    at2 fillPR (reservePlan P) g = withOne 1 (at2 fillPR P g) := by
  let i := G (meter (StockFillFrozen.start P g) (P ⊕ₚ P))
  let r : M := consN (single 4) Z
  have h := fill_framed P g r Z nz
  have e : attach (StockFillFrozen.start P g) r Z = pairN (consN (work P g) r) Z := by
    rw [attach,StockFillFrozen.start,fstPair,sndPair,app_cons,app_zero,app_zero]
  have f := h.2
  rw [e] at f
  have r0 : run tick (S (S i)) (StockFillFrozen.start (reservePlan P) g) =
      pairN Z (consN (withOne 1 (at2 fillPR P g)) Z) := by
    rw [runS,show S i = O ⊕ₚ i from (by rw [O,addSucc,addZero]),runPlus,O,runS,runZ,cap_tick]
    change at1 tick (run tick i (pairN (consN (work P g) r) Z)) = _
    rw [f]
    exact cap_link _
  have lo : S P ≤ₚ reservePlan P := by
    change S P ≤ₚ consN _ (consN P Z)
    exact leTrans (leSucc (leTrans (leParts P Z) (StockPairRaw.pair_large P Z)))
      (leTrans (leStep _) (consGrows _ _))
  have bound := twice_mono lo
  rw [twiceS] at bound
  rw [exact_at _ _ _ _ r0 (leTrans (leSucc (leSucc h.1)) bound),headCons]

def sourcePrice (L R g : M) := at2 fillPR (reservePlan (pushPlan L R)) g
def destinationPrice (L R g : M) := at2 fillPR R (consN (fnVal L g) g)

theorem rule (L R g : M) (rN : R ≠ Z) :
    Window O (sourcePrice L R g) (destinationPrice L R g) := by
  constructor
  rw [withdrawM_one]
  unfold sourcePrice destinationPrice
  rw [fill_cap _ _ (show pushPlan L R ≠ Z from Equations.nz _),fill_push _ _ _ rN,StockNextRows.next_cap]

#print axioms rule
end Aperture.PRA.StockModelCutPrice
