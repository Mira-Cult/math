import StockSponsorPRAAnchoredLine
import SourceProofTransport.Indexed.StockIndexedUnifiedPRRawPaint

/-! PR nominal paint on scheduled arithmetic word, preserving stored
hypothesis occurrence indices under every lawful endpoint paint. Draft. -/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.PRA.Anchored
open Aperture.Bridge (PR)
open Aperture.Code (one two first second)
open Aperture.PRA
open StockIndexedUnifiedPRArithmetic (field matchTag)
open StockIndexedUnifiedPRTable (priorPR)
open StockIndexedUnifiedPRTableAt (appendAt tableAt)

attribute [local instance] Classical.propDecidable

variable {M : Type} [Ops M] [Model M]

/-- `f` is the actual PR term transform with a fixed packed scope in
argument 2. A hypothesis anchor is never in the domain of `f`. -/
def paintStep (f : PR 2) : PR 3 :=
  let d : PR 3 := .proj 0
  let table : PR 3 := .proj 1
  let rho : PR 3 := .proj 2
  let c := fun i => priorPR d (field d i) table
  let e := fun i => two f (field d i) rho
  matchTag d 0 (pNode3 0 (e 1) (e 2) (field d 3))
    (matchTag d 1 (pNode1 1 (e 1))
      (matchTag d 2 (pNode1 2 (c 1))
        (matchTag d 3 (pNode2 3 (c 1) (c 2))
          (matchTag d 4 (pNode1 4 (c 1))
            (matchTag d 5 (pNode2 5 (c 1) (c 2))
              (matchTag d 6 (pNode2 6 (c 1) (c 2))
                (matchTag d 7 (pNode3 7 (e 1) (e 2) (c 3))
                  (matchTag d 8 (pNode1 8 (e 1))
                    (matchTag d 9 (pNode2 9 (e 1) (e 2))
                      (matchTag d 10 (pNode1 10 (e 1))
                        (matchTag d 11 (pNode2 11 (e 1) (e 2)) d)))))))))))

def paintPR (f : PR 2) : PR 2 := appendAt (paintStep f)
def paintM (f : PR 2) (d rho : M) : M := at2 (paintPR f) d rho

def specializeLinePR : PR 2 := paintPR StockIndexedUnifiedPRRawPaint.paintPR

theorem paint_rec (f : PR 2) (d rho : M) :
    let t := fieldM d 0
    let c := fun i => paintM f (fieldM d i) rho
    let e := fun i => at2 f (fieldM d i) rho
    paintM f d rho =
      if t = lit 0 then node3M 0 (e 1) (e 2) (fieldM d 3)
      else if t = lit 1 then node1M 1 (e 1)
      else if t = lit 2 then node1M 2 (c 1)
      else if t = lit 3 then node2M 3 (c 1) (c 2)
      else if t = lit 4 then node1M 4 (c 1)
      else if t = lit 5 then node2M 5 (c 1) (c 2)
      else if t = lit 6 then node2M 6 (c 1) (c 2)
      else if t = lit 7 then node3M 7 (e 1) (e 2) (c 3)
      else if t = lit 8 then node1M 8 (e 1)
      else if t = lit 9 then node2M 9 (e 1) (e 2)
      else if t = lit 10 then node1M 10 (e 1)
      else if t = lit 11 then node2M 11 (e 1) (e 2)
      else d := by
  intro t c e
  change at2 (appendAt (paintStep f)) d rho = _
  rw [appendAt_eq]
  let tab := at2 (tableAt (paintStep f)) d rho
  let a := push d (push tab (push rho Fin.elim0))
  change eval (paintStep f) a = _
  have a0 : eval (.proj 0 : PR 3) a = d := by rw [Equations.proj]; rfl
  have a1 : eval (.proj 1 : PR 3) a = tab := by rw [Equations.proj]; rfl
  have a2 : eval (.proj 2 : PR 3) a = rho := by rw [Equations.proj]; rfl
  simp only [paintStep,pMatchIte,pNode1E,pNode2E,pNode3E,fieldE,priorE,twoE,a0,a1,a2]
  by_cases t0 : t = lit 0
  · rw [ite_eq_left t0,ite_eq_left t0]
  · rw [ite_eq_right t0,ite_eq_right t0]
    have hnz : d ≠ Z := nz_of_field0_ne_zero (by rwa [lit_zero] at t0)
    rw [priorM_tableAtM (paintStep f) rho (fieldM_lt_any hnz 1),
      priorM_tableAtM (paintStep f) rho (fieldM_lt_any hnz 2),
      priorM_tableAtM (paintStep f) rho (fieldM_lt_any hnz 3)]
    rfl

theorem exact_painted_hyp_fields (f : PR 2) (x y i rho : M) :
    paintM f (hypM x y i) rho = hypM (at2 f x rho) (at2 f y rho) i := by
  unfold hypM
  rw [paint_rec,fieldM_node3_0,ite_eq_left rfl]
  dsimp only
  rw [fieldM_node3_1,fieldM_node3_2,fieldM_node3_3]

theorem exact_painted_hyp_slot (f : PR 2) (x y i rho : M) :
    at1 pickPR (paintM f (hypM x y i) rho) = i := by
  rw [exact_painted_hyp_fields,pick_exact]

theorem exact_painted_hyp_check {f : PR 2} {paint : M → M} {x y i rho F D : M}
    (W : FrameMap paint F D)
    (hp : HypOK (hypM x y i) F)
    (eqSign : paint (sPosM (eEqM x y)) =
      sPosM (eEqM (at2 f x rho) (at2 f y rho))) :
    HypOK (paintM f (hypM x y i) rho) D := by
  rw [exact_painted_hyp_fields]
  apply privateHead_preserves_hit W hp
  · simp only [hypM,fieldM_node3_3]
  · simpa only [hypM,fieldM_node3_1,fieldM_node3_2] using eqSign

/-- The same renderer used by the old line planner is run once while
writing an original lexical instruction. A future specialization calls
specializeLinePR, never this initializer. -/
def decorateStep : PR 3 :=
  let d : PR 3 := .proj 0
  let table : PR 3 := .proj 1
  let F : PR 3 := .proj 2
  let c := fun i => priorPR d (field d i) table
  let x := field d 1
  let y := field d 2
  let j := two firstSlotPR (pNode1 17 (pNode2 8 x y)) F
  matchTag d 0 (pNode3 0 x y (Aperture.Code.inc j))
    (matchTag d 2 (pNode1 2 (c 1)) (matchTag d 3 (pNode2 3 (c 1) (c 2))
      (matchTag d 4 (pNode1 4 (c 1)) (matchTag d 5 (pNode2 5 (c 1) (c 2))
        (matchTag d 6 (pNode2 6 (c 1) (c 2)) (matchTag d 7 (pNode3 7 x y (c 3)) d))))))

def decoratePR : PR 2 := appendAt decorateStep
def decorateM (d F : M) : M := at2 decoratePR d F

theorem decorate_rec (d F : M) :
    let t := fieldM d 0
    let c := fun i => decorateM (fieldM d i) F
    let x := fieldM d 1
    let y := fieldM d 2
    decorateM d F =
      if t = lit 0 then hypM x y (firstSlotM (sPosM (eEqM x y)) F)
      else if t = lit 2 then node1M 2 (c 1)
      else if t = lit 3 then node2M 3 (c 1) (c 2)
      else if t = lit 4 then node1M 4 (c 1)
      else if t = lit 5 then node2M 5 (c 1) (c 2)
      else if t = lit 6 then node2M 6 (c 1) (c 2)
      else if t = lit 7 then node3M 7 x y (c 3)
      else d := by
  intro t c x y
  change at2 (appendAt decorateStep) d F = _
  rw [appendAt_eq]
  let tab := at2 (tableAt decorateStep) d F
  let a := push d (push tab (push F Fin.elim0))
  change eval decorateStep a = _
  have a0 : eval (.proj 0 : PR 3) a = d := by rw [Equations.proj]; rfl
  have a1 : eval (.proj 1 : PR 3) a = tab := by rw [Equations.proj]; rfl
  have a2 : eval (.proj 2 : PR 3) a = F := by rw [Equations.proj]; rfl
  simp only [decorateStep,pMatchIte,pNode1E,pNode2E,pNode3E,fieldE,priorE,twoE,incE,a0,a1,a2]
  by_cases t0 : t = lit 0
  · rw [ite_eq_left t0,ite_eq_left t0]
    rfl
  · rw [ite_eq_right t0,ite_eq_right t0]
    have hnz : d ≠ Z := nz_of_field0_ne_zero (by rwa [lit_zero] at t0)
    rw [priorM_tableAtM decorateStep F (fieldM_lt_any hnz 1),
      priorM_tableAtM decorateStep F (fieldM_lt_any hnz 2),
      priorM_tableAtM decorateStep F (fieldM_lt_any hnz 3)]
    rfl

theorem decorate_hyp_valid (x y F : M) (hm : memM (sPosM (eEqM x y)) F = O) :
    HypOK (decorateM (node2M 0 x y) F) F := by
  rw [decorate_rec,fieldM_node2_0,ite_eq_left rfl,fieldM_node2_1,fieldM_node2_2]
  refine ⟨?_,?_,?_⟩
  · rw [hypM,fieldM_node3_3]
    exact Equations.nz _
  · rw [pick_exact]
    exact (firstSlot_hit hm).1
  · rw [pick_exact,hypM,fieldM_node3_1,fieldM_node3_2]
    exact (firstSlot_hit hm).2

theorem decorate_hyp_price (x y F : M) :
    slotsM (decorateM (node2M 0 x y) F) F = lineSlotsM (node2M 0 x y) F := by
  rw [decorate_rec,fieldM_node2_0,ite_eq_left rfl,fieldM_node2_1,fieldM_node2_2]
  rw [slots_rec,lineSlotsM_rec,hypM,fieldM_node3_0,fieldM_node2_0,
    ite_eq_left rfl,ite_eq_left rfl]
  rw [pick_model,fieldM_node3_3,predS,fieldM_node2_1,fieldM_node2_2]

end StockSponsor.PRA.Anchored
#print axioms StockSponsor.PRA.Anchored.paint_rec
#print axioms StockSponsor.PRA.Anchored.exact_painted_hyp_fields
#print axioms StockSponsor.PRA.Anchored.exact_painted_hyp_check
#print axioms StockSponsor.PRA.Anchored.decorate_rec
#print axioms StockSponsor.PRA.Anchored.decorate_hyp_valid
#print axioms StockSponsor.PRA.Anchored.decorate_hyp_price
