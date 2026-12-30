import StockD4CodeArithmetic
import StockD4CodeSpecializeHeader
import StockSponsorPRAAnchoredLinePaint
import StockSponsorPRAAnchoredLineMembership

/-! One complete arbitrary-model arithmetic specialization boundary.
This is an actual tag-12 instruction containing one hypothesis leaf,
not a theorem about unrestricted encapsulated original Code. -/
set_option autoImplicit false
set_option warningAsError true

namespace Aperture.PRA.StockD4CodeArithmetic
open Bridge Code
open StockSponsor.PRA
open StockSponsor.PRA.Anchored
open StockD4CodeHeader (frame plan instr mk specializePR specialize_eval specialize_plan initialRenPR plan_eval)
open StockD4CodeSigned (vals)
open StockIndexedUnifiedPRArithmetic (field)
open StockIndexedUnifiedPRRawRoles (lenPR)

attribute [local instance] Classical.propDecidable

variable {M : Type} [Ops M] [Model M]

def paintClashInstr : PR 2 :=
  let ins := field (.proj 0) 3
  pNode2 12 (field ins 1) (two specializeLinePR (field ins 2) (.proj 1))

def specializeClashPR : PR 2 := specializePR paintClashInstr

theorem paintClashInstr_eval (c rho : M) :
    at2 paintClashInstr c rho =
      node2M 12 (fieldM (instr c) 1)
        (paintM StockIndexedUnifiedPRRawPaint.paintPR (fieldM (instr c) 2) rho) := by
  unfold at2 paintClashInstr
  simp only [pNode2E,fieldE,twoE,Equations.proj]
  rfl

def clashWord (F x y j i : M) : M :=
  mk F (chargeLineM (consN i Z) (argOneM useLineM (argSlotM j)))
    (node2M 12 j (hypM x y i))

theorem preserves_concrete_clash (step : PR 2) {F x y j i s n t : M}
    (src : HypOK (hypM x y i) F)
    (target : j <ₚ at1 lenPR F ∧ valAtM j F = sNegM (eEqM x y)) :
    let v := pairN (pairN s n) t
    let c := clashWord F x y j i
    let c' := at2 specializeClashPR c v
    eval clash (vals step c') = O ∧ plan c' = plan c := by
  intro v c c'
  let rho := at1 initialRenPR v
  let fx := at2 StockIndexedUnifiedPRRawPaint.paintPR x rho
  let fy := at2 StockIndexedUnifiedPRRawPaint.paintPR y rho
  let D := at2 frameAtPR F rho
  let P := chargeLineM (consN i Z) (argOneM useLineM (argSlotM j))
  have ec : c' = mk D P (node2M 12 j (hypM fx fy i)) := by
    change at2 (specializePR paintClashInstr) c v = _
    have cf : frame c = F := StockD4CodeHeader.frame_mk _ _ _
    have cp : plan c = chargeLineM (consN i Z) (argOneM useLineM (argSlotM j)) :=
      StockD4CodeHeader.plan_mk _ _ _
    have ci : instr c = node2M 12 j (hypM x y i) := StockD4CodeHeader.instr_mk _ _ _
    rw [specialize_eval,paintClashInstr_eval,cf,cp,ci,fieldM_node2_1,fieldM_node2_2,
      exact_painted_hyp_fields] <;> rfl
  have positive : HypOK (hypM fx fy i) D := by
    have use := exact_painted_hyp_check (rawFrameMap F rho) src (signPaint_eq x y rho)
    rwa [exact_painted_hyp_fields] at use
  have negative : j <ₚ at1 lenPR D ∧ valAtM j D = sNegM (eEqM fx fy) := by
    refine ⟨?_,?_⟩
    · rw [show at1 lenPR D = at1 lenPR F from (rawFrameMap F rho).len]
      exact target.1
    · rw [show valAtM j D = at2 signMapPR (valAtM j F) rho from selected_signed_paint rho target.1,
        target.2,signPaint_negEq]
  refine ⟨?_,?_⟩
  · apply (clash_eval step c').mpr
    rw [ec,StockD4CodeHeader.instr_mk,StockD4CodeHeader.frame_mk,StockD4CodeHeader.plan_mk,
      fieldM_node2_1,fieldM_node2_2]
    have tag : fieldM (hypM fx fy i) 0 = lit 0 := fieldM_node3_0 0 fx fy (S i)
    refine ⟨(check_tag0 _ _ tag).mpr positive,?_,?_⟩
    · rw [lineEndsM_rec,ite_eq_left tag,hypM,fieldM_node3_1,fieldM_node3_2,fstPair,sndPair]
      exact negative
    · rw [slots_rec,ite_eq_left tag,pick_exact] <;> rfl
  · change plan (at2 (specializePR paintClashInstr) c v) = plan c
    simpa only [plan_eval] using specialize_plan paintClashInstr c v

/-- An actual coded leaf checker with the same header and bounded
table semantics as the common checker. Other tags fail closed here. -/
def clashLeafStep : PR 2 :=
  pAnd StockD4CodeBasic.header
    (StockIndexedUnifiedPRArithmetic.matchTag StockD4CodeBasic.i 12 clash .zero)

def clashLeafOk : PR 2 := StockD4CodeHeader.okPR clashLeafStep

theorem accepts_mk_clash (F q ins : M) (nz : q ≠ Z) (tag : fieldM ins 0 = lit 12)
    (h : eval clash (vals clashLeafStep (mk F q ins)) = O) :
    at2 clashLeafOk (mk F q ins) F = O := by
  let w := mk F q ins
  apply (StockD4CodeHeader.ok_eval _ _ _).mpr
  refine ⟨StockD4CodeHeader.frame_mk _ _ _,?_⟩
  rw [StockActualTable.result_at]
  let v := vals clashLeafStep w
  change eval clashLeafStep v = O
  rw [clashLeafStep,StockD4CodeHeader.and_eval,StockD4CodeBasic.header,
    StockD4CodeHeader.and_eval,StockD4CodeHeader.eq_eval,StockD4CodeHeader.nz_eval,
    StockD4CodeHeader.packed,pMatchIte]
  have a := StockD4CodeSigned.fields clashLeafStep w
  have a0 : eval StockD4CodeBasic.W v = w := a.1
  have a1 : eval StockD4CodeBasic.f v = F := a.2.1.trans (StockD4CodeHeader.frame_mk _ _ _)
  have a2 : eval StockD4CodeBasic.p v = q := a.2.2.1.trans (StockD4CodeHeader.plan_mk _ _ _)
  have a3 : eval StockD4CodeBasic.i v = ins := a.2.2.2.trans (StockD4CodeHeader.instr_mk _ _ _)
  rw [a0,a1,a2,a3,ite_eq_left tag]
  exact ⟨⟨rfl,nz⟩,h⟩

theorem specializes_accepted_anchored_hyp {F x y j i s n t : M}
    (src : HypOK (hypM x y i) F)
    (target : j <ₚ at1 lenPR F ∧ valAtM j F = sNegM (eEqM x y)) :
    let v := pairN (pairN s n) t
    let c := clashWord F x y j i
    let c' := at2 specializeClashPR c v
    let D := at2 frameAtPR F (at1 initialRenPR v)
    at2 clashLeafOk c' D = O ∧ at1 StockD4CodeHeader.planPR c' = at1 StockD4CodeHeader.planPR c := by
  intro v c c' D
  let rho := at1 initialRenPR v
  let X := at2 StockIndexedUnifiedPRRawPaint.paintPR x rho
  let Y := at2 StockIndexedUnifiedPRRawPaint.paintPR y rho
  let q := chargeLineM (consN i Z) (argOneM useLineM (argSlotM j))
  let ins := node2M 12 j (hypM X Y i)
  have ec : c' = mk D q ins := by
    change at2 (specializePR paintClashInstr) c v = _
    have cf : frame c = F := StockD4CodeHeader.frame_mk _ _ _
    have cp : plan c = chargeLineM (consN i Z) (argOneM useLineM (argSlotM j)) :=
      StockD4CodeHeader.plan_mk _ _ _
    have ci : instr c = node2M 12 j (hypM x y i) := StockD4CodeHeader.instr_mk _ _ _
    rw [specialize_eval,paintClashInstr_eval,cf,cp,ci,fieldM_node2_1,fieldM_node2_2,
      exact_painted_hyp_fields] <;> rfl
  have h := preserves_concrete_clash (s:=s) (n:=n) (t:=t) clashLeafStep src target
  change eval clash (vals clashLeafStep c') = O ∧ plan c' = plan c at h
  have hq : q ≠ Z := by
    unfold q chargeLineM planReserveM
    exact node1M_ne_zero _ _
  have ht : fieldM ins 0 = lit 12 := fieldM_node2_0 12 j (hypM X Y i)
  refine ⟨?_,by simpa only [plan_eval] using h.2⟩
  rw [ec] at h ⊢
  exact accepts_mk_clash D q ins hq ht h.1

end Aperture.PRA.StockD4CodeArithmetic
#print axioms Aperture.PRA.StockD4CodeArithmetic.preserves_concrete_clash
#print axioms Aperture.PRA.StockD4CodeArithmetic.accepts_mk_clash
#print axioms Aperture.PRA.StockD4CodeArithmetic.specializes_accepted_anchored_hyp
