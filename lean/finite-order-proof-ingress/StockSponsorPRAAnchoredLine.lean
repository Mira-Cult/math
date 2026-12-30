import StockSponsorPRACellsLaws
import StockSponsorPRAStrip

/-! Staged arithmetic uses anchored hypotheses. Ordinary completed Line
proofs keep their existing unindexed semantic check. Draft; not yet run. -/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.PRA.Anchored
open Aperture.Bridge (PR)
open Aperture.Code (one two ltIf chooseZero inc pred)
open Aperture.PRA
open StockIndexedUnifiedPRScaffold (valuePR)
open StockIndexedUnifiedPRPaint (pushPR)
open StockIndexedUnifiedPRRawRoles (lenPR)
open StockIndexedUnifiedPRArithmetic (field matchTag)
open StockIndexedUnifiedPRTable (priorPR)
open StockIndexedUnifiedPRTableAt (appendAt tableAt)
open Aperture.PRA.StockWordFields (push_model)
open Aperture.PRA.StockRawAppend (app appPR app_exact value_model)

attribute [local instance] Classical.propDecidable

variable {M : Type} [Ops M] [Model M]

/-- Tag 0 stores endpoints and an exact slot plus one. Zero denotes
an unannotated old hypothesis, never admitted as a pending subtask. -/
def hypM (x y i : M) : M := node3M 0 x y (S i)

def pickPR : PR 1 := one pred (field (.proj 0) 3)

theorem pick_model (d : M) : at1 pickPR d = Aperture.PRA.P (fieldM d 3) := by
  unfold at1 pickPR
  rw [oneE, predE, fieldE, Equations.proj] <;> rfl

def checkAtPR : PR 2 :=
  let d : PR 2 := .proj 0
  let F : PR 2 := .proj 1
  let i := one pickPR d
  let sign := pNode1 17 (pNode2 8 (field d 1) (field d 2))
  chooseZero (field d 3) .zero
    (ltIf i (one lenPR F) (pEq (valuePR i F) sign) .zero)

def HypOK (d F : M) : Prop :=
  fieldM d 3 ≠ Z ∧
  at1 pickPR d <ₚ at1 lenPR F ∧
  valAtM (at1 pickPR d) F = sPosM (eEqM (fieldM d 1) (fieldM d 2))

theorem pick_exact (x y i : M) : at1 pickPR (hypM x y i) = i := by
  rw [pick_model,hypM,fieldM_node3_3,predS]

theorem checkAt_exact (d F : M) : at2 checkAtPR d F = O ↔ HypOK d F := by
  let a := push d (push F Fin.elim0)
  have st0 : eval (field (.proj 0) 3 : PR 2) a = fieldM d 3 := by
    rw [fieldE, Equations.proj]
    rfl
  have st1 : eval (one pickPR (.proj 0) : PR 2) a = at1 pickPR d := by
    rw [oneE, Equations.proj]
    rfl
  have st2 : eval (one lenPR (.proj 1) : PR 2) a = at1 lenPR F := by
    rw [oneE, Equations.proj]
    rfl
  change eval (chooseZero (field (.proj 0) 3) .zero
    (ltIf (one pickPR (.proj 0)) (one lenPR (.proj 1))
      (pEq (valuePR (one pickPR (.proj 0)) (.proj 1))
        (pNode1 17 (pNode2 8 (field (.proj 0) 1) (field (.proj 0) 2)))) .zero)) a
      = O ↔ _
  rw [chooseE, st0]
  by_cases h : fieldM d 3 = Z
  · rw [h, condZ, Equations.zero]
    exact ⟨fun e => False.elim (zeroNeOne e), fun e => False.elim (e.1 h)⟩
  · rw [← pos h, condS]
    by_cases fit : at1 pickPR d <ₚ at1 lenPR F
    · rw [ltIfTrue _ _ _ _ a (by rwa [st1,st2]), pEqE]
      have l : eval (valuePR (one pickPR (.proj 0)) (.proj 1) : PR 2) a =
          valAtM (at1 pickPR d) F := by
        rw [value_model, st1, Equations.proj]
        rfl
      have rr : eval (pNode1 17 (pNode2 8 (field (.proj 0) 1) (field (.proj 0) 2)) : PR 2) a =
          sPosM (eEqM (fieldM d 1) (fieldM d 2)) := by
        rw [pNode1E, pNode2E, fieldE, fieldE, Equations.proj]
        rfl
      rw [l,rr,ite_one_iff]
      exact ⟨fun e => ⟨h,fit,e⟩, fun e => e.2.2⟩
    · have le : at1 lenPR F ≤ₚ at1 pickPR d := by
        rcases leOrLt (at1 lenPR F) (at1 pickPR d) with z|z
        · exact z
        · exact False.elim (fit z)
      rw [ltIfFalse _ _ _ _ a (by rwa [st1,st2]), Equations.zero]
      exact ⟨fun e => False.elim (zeroNeOne e), fun e => False.elim (fit e.2.1)⟩

/-- A local paint relationship on the exact ordered signed row data.
Not an equality of pretty-printed carries or a recovery from proof erasure. -/
structure FrameMap (paint : M → M) (F D : M) : Prop where
  len : at1 lenPR D = at1 lenPR F
  atSlot : ∀ i : M, i <ₚ at1 lenPR F →
    valAtM i D = paint (valAtM i F)

theorem privateHead_preserves_hit {paint : M → M} {F D d e : M}
    (W : FrameMap paint F D) (q : HypOK d F)
    (sameSlot : fieldM e 3 = fieldM d 3)
    (signed : paint (sPosM (eEqM (fieldM d 1) (fieldM d 2))) =
      sPosM (eEqM (fieldM e 1) (fieldM e 2))) : HypOK e D := by
  have h : at1 pickPR e = at1 pickPR d := by
    rw [pick_model,pick_model,sameSlot]
  refine ⟨by simpa only [sameSlot] using q.1, by rw [h,W.len]; exact q.2.1, ?_⟩
  rw [h,W.atSlot _ q.2.1,q.2.2,signed]

/-- The exact ordered stored slots feed the existing sponsor Plan, not a
new Plan charge. Runtime arithmetic should use this same pickPR. -/
def slotsStepPR : PR 3 :=
  let d : PR 3 := .proj 0
  let table : PR 3 := .proj 1
  let x := priorPR d (field d 1) table
  let y := priorPR d (field d 2) table
  let z := priorPR d (field d 3) table
  matchTag d 0 (pushPR (one pickPR d) .zero)
    (matchTag d 2 x (matchTag d 3 (two appPR x y)
      (matchTag d 4 x (matchTag d 5 (two appPR x y)
        (matchTag d 6 (two appPR x y) (matchTag d 7 z .zero))))))

def slotsPR : PR 2 := appendAt slotsStepPR

/-- Completes the occurrence side of the original line check. The old
lineCheckPR stays in the conjunction for old endpoint and shape checks. -/
def checkStepPR : PR 3 :=
  let d : PR 3 := .proj 0
  let table : PR 3 := .proj 1
  let F : PR 3 := .proj 2
  let yes := inc (.zero : PR 3)
  let x := priorPR d (field d 1) table
  let y := priorPR d (field d 2) table
  let z := priorPR d (field d 3) table
  matchTag d 0 (two checkAtPR d F)
    (matchTag d 1 yes (matchTag d 2 x (matchTag d 3 (pAnd x y)
      (matchTag d 4 x (matchTag d 5 (pAnd x y) (matchTag d 6 (pAnd x y)
        (matchTag d 7 z (matchTag d 8 yes (matchTag d 9 yes
          (matchTag d 10 yes (matchTag d 11 yes .zero)))))))))))

def checkPR : PR 2 :=
  pAnd lineCheckPR (appendAt checkStepPR)

def slotsM (d C : M) : M := at2 slotsPR d C

theorem slots_rec (d C : M) :
    let t := fieldM d 0
    let f1 := fieldM d 1
    let f2 := fieldM d 2
    let f3 := fieldM d 3
    slotsM d C =
      if t = lit 0 then consN (at1 pickPR d) Z
      else if t = lit 2 then slotsM f1 C
      else if t = lit 3 then app (slotsM f1 C) (slotsM f2 C)
      else if t = lit 4 then slotsM f1 C
      else if t = lit 5 then app (slotsM f1 C) (slotsM f2 C)
      else if t = lit 6 then app (slotsM f1 C) (slotsM f2 C)
      else if t = lit 7 then slotsM f3 C
      else Z := by
  intro t f1 f2 f3
  unfold slotsM slotsPR
  conv => lhs; rw [appendAt_eq]
  let table := at2 (tableAt slotsStepPR) d C
  let args := push d (push table (push C Fin.elim0))
  change eval slotsStepPR args = _
  have dp : eval (.proj 0 : PR 3) args = d := by rw [Equations.proj]; rfl
  have tp : eval (.proj 1 : PR 3) args = table := by rw [Equations.proj]; rfl
  simp only [slotsStepPR,pMatchIte,push_model,twoE,oneE,priorE,fieldE,
    dp,tp,Equations.zero,app_exact]
  by_cases h0 : t = lit 0
  · rw [ite_eq_left h0,ite_eq_left h0]
  · rw [ite_eq_right h0,ite_eq_right h0]
    have hne : d ≠ Z := nz_of_field0_ne_zero (by rwa [lit_zero] at h0)
    rw [priorM_tableAtM slotsStepPR C (fieldM_lt_any hne 1),
      priorM_tableAtM slotsStepPR C (fieldM_lt_any hne 2),
      priorM_tableAtM slotsStepPR C (fieldM_lt_any hne 3)] <;> rfl

/-- The paid hypothesis branch, factored from arithNextPR.
Projection 0 = line; projection 1 = exact ordered lexical values;
projection 2 = current return continuation. -/
def playHypPR : PR 3 :=
  pNode3 1 (valuePR (one pickPR (.proj 0)) (.proj 1)) (pNode1 12 (.proj 2)) .zero

theorem playHyp_exact (d g j : M) :
    at3 playHypPR d g j =
      cmdPlayM (valAtM (at1 pickPR d) g) (cTakeLineM j) Z := by
  unfold at3 playHypPR
  rw [pNode3E,value_model,oneE,pNode1E,Equations.proj,Equations.proj,
    Equations.proj,Equations.zero]
  rfl

theorem paidHyp_reads (B : CodeBackend) {d F g C : M}
    (h : HypOK d F) (envOK : envOkM B g C = O) (envTy : envTyM B g C = F) :
    cellOkM B (valAtM (at1 pickPR d) g) C = O ∧
    cellTyM B (valAtM (at1 pickPR d) g) C =
      sPosM (eEqM (fieldM d 1) (fieldM d 2)) := by
  have hit : at1 pickPR d <ₚ at1 lenPR g := by
    rw [← envOkM_len B g C,envTy]
    exact h.2.1
  have hv := envOkM_valAtM B envOK hit
  rw [envTy,h.2.2] at hv
  exact hv

end StockSponsor.PRA.Anchored
#print axioms StockSponsor.PRA.Anchored.checkAt_exact
#print axioms StockSponsor.PRA.Anchored.privateHead_preserves_hit
#print axioms StockSponsor.PRA.Anchored.slots_rec
#print axioms StockSponsor.PRA.Anchored.playHyp_exact
#print axioms StockSponsor.PRA.Anchored.paidHyp_reads
