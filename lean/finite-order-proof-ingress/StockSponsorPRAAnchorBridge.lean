import StockSponsorPRAFromTree
import StockSponsorPRAAnchoredLineMembership

/-!
**Search terms** · ILine | anchored arithmetic | slot successor | occurrence collision |
delayed tree expansion | pending cost | specialization

Translate a checked explicit-slot word after painting. Only hypotheses change
representation. In particular this pass never searches the painted context.
The induction follows annotateLineM_sound, with two independent checks on the
output (ordinary line validity and bounded occurrence validity).
-/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.PRA.Anchored
open Aperture.Bridge (PR)
open Aperture.Code (one two inc chooseZero eqIf)
open Aperture.PRA
open StockIndexedUnifiedPRTable (priorPR)
open StockIndexedUnifiedPRTableAt (tableAt appendAt)
open StockIndexedUnifiedPRArithmetic (field matchTag)

attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Model M]

def marked (d F : M) := at2 (appendAt checkStepPR) d F

theorem check_split (d F : M) :
    at2 checkPR d F = O ↔ lineCheckM d F = O ∧ marked d F = O := by
  unfold at2 checkPR
  rw [pAndE, ite_one_iff]
  rfl

theorem marked_rec (d F : M) :
    let t := fieldM d 0
    let x := marked (fieldM d 1) F
    let y := marked (fieldM d 2) F
    let z := marked (fieldM d 3) F
    marked d F =
      if t = lit 0 then at2 checkAtPR d F
      else if t = lit 1 then O
      else if t = lit 2 then x
      else if t = lit 3 then (if x = O ∧ y = O then O else Z)
      else if t = lit 4 then x
      else if t = lit 5 then (if x = O ∧ y = O then O else Z)
      else if t = lit 6 then (if x = O ∧ y = O then O else Z)
      else if t = lit 7 then z
      else if t = lit 8 then O
      else if t = lit 9 then O
      else if t = lit 10 then O
      else if t = lit 11 then O else Z := by
  intro t x y z
  rw [marked, appendAt_eq]
  let tb := at2 (tableAt checkStepPR) d F
  change at3 checkStepPR d tb F = _
  unfold at3 checkStepPR
  have hp0 : push d (push tb (push F Fin.elim0)) 0 = d := rfl
  have hp1 : push d (push tb (push F Fin.elim0)) 1 = tb := rfl
  have hp2 : push d (push tb (push F Fin.elim0)) 2 = F := rfl
  simp only [pMatchIte, pAndE, incE, Equations.zero, twoE, priorE, fieldE, Equations.proj, hp0, hp1, hp2]
  by_cases h : t = lit 0
  · rw [ite_eq_left h, ite_eq_left h]
  rw [ite_eq_right h, ite_eq_right h]
  have hnz : d ≠ Z := fun ez => h (by dsimp only [t]; rw [ez, fieldM_Z, lit_zero])
  rw [priorM_tableAtM checkStepPR F (fieldM_lt_any hnz 1),
    priorM_tableAtM checkStepPR F (fieldM_lt_any hnz 2),
    priorM_tableAtM checkStepPR F (fieldM_lt_any hnz 3)]
  rfl

local macro "peel_tag" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| repeat first
    | rw [ite_eq_left (rfl : (lit _ : _) = lit _)] $(loc)?
    | rw [ite_eq_right (lit_ne (by decide))] $(loc)?)

def anchorStepPR : PR 3 :=
  let d := PR.proj 0
  let tb := PR.proj 1
  let f1 := field d 1
  let f2 := field d 2
  let f3 := field d 3
  let p1 := priorPR d f1 tb
  let p2 := priorPR d f2 tb
  let p3 := priorPR d f3 tb
  matchTag d 0 (pNode3 0 f1 f2 (inc f3))
    (matchTag d 1 (pNode1 1 f1)
    (matchTag d 2 (pNode1 2 p1)
    (matchTag d 3 (pNode2 3 p1 p2)
    (matchTag d 4 (pNode1 4 p1)
    (matchTag d 5 (pNode2 5 p1 p2)
    (matchTag d 6 (pNode2 6 p1 p2)
    (matchTag d 7 (pNode3 7 f1 f2 p3)
    (matchTag d 8 (pNode1 8 f1)
    (matchTag d 9 (pNode2 9 f1 f2)
    (matchTag d 10 (pNode1 10 f1)
    (matchTag d 11 (pNode2 11 f1 f2) d)))))))))))

def anchorPR : PR 2 := appendAt anchorStepPR
def anchorM (d F0 : M) : M := at2 anchorPR d F0

theorem anchorM_rec (d F0 : M) :
    let t := fieldM d 0
    let f1 := fieldM d 1
    let f2 := fieldM d 2
    let f3 := fieldM d 3
    anchorM d F0 =
      if t = lit 0 then hypM f1 f2 f3
      else if t = lit 1 then node1M 1 f1
      else if t = lit 2 then node1M 2 (anchorM f1 F0)
      else if t = lit 3 then node2M 3 (anchorM f1 F0) (anchorM f2 F0)
      else if t = lit 4 then node1M 4 (anchorM f1 F0)
      else if t = lit 5 then node2M 5 (anchorM f1 F0) (anchorM f2 F0)
      else if t = lit 6 then node2M 6 (anchorM f1 F0) (anchorM f2 F0)
      else if t = lit 7 then node3M 7 f1 f2 (anchorM f3 F0)
      else if t = lit 8 then node1M 8 f1
      else if t = lit 9 then node2M 9 f1 f2
      else if t = lit 10 then node1M 10 f1
      else if t = lit 11 then node2M 11 f1 f2
      else d := by
  intro t f1 f2 f3
  rw [anchorM, anchorPR, appendAt_eq]
  let tb := at2 (tableAt anchorStepPR) d F0
  change at3 anchorStepPR d tb F0 = _
  unfold at3 anchorStepPR
  have hp0 : push d (push tb (push F0 Fin.elim0)) 0 = d := rfl
  have hp1 : push d (push tb (push F0 Fin.elim0)) 1 = tb := rfl
  simp only [pMatchIte, pNode3E, pNode2E, pNode1E, incE, priorE, fieldE, Equations.proj, hp0, hp1]
  by_cases c0 : t = lit 0
  · rw [ite_eq_left c0, ite_eq_left c0]; rfl
  rw [ite_eq_right c0, ite_eq_right c0]
  have hnz : d ≠ Z := fun ez => c0 (by dsimp only [t]; rw [ez, fieldM_Z, lit_zero])
  rw [priorM_tableAtM anchorStepPR F0 (fieldM_lt_any hnz 1),
    priorM_tableAtM anchorStepPR F0 (fieldM_lt_any hnz 2),
    priorM_tableAtM anchorStepPR F0 (fieldM_lt_any hnz 3)]
  rfl

theorem anchorM_sound {d F0 : M} (hok : iLineCheckM d F0 = O) :
    at2 checkPR (anchorM d F0) F0 = O ∧
    slotsM (anchorM d F0) F0 = iLineSlotsM d ∧
    lineEndsM (anchorM d F0) = lineEndsM d := by
  let q : PR 2 :=
    let ad := two anchorPR (.proj 0) (.proj 1)
    chooseZero (eqIf (two iLineCheckPR (.proj 0) (.proj 1)) (inc .zero) (inc .zero) .zero) .zero
      (eqIf (pAnd (two checkPR ad (.proj 1))
        (pAnd (pEq (two slotsPR ad (.proj 1)) (one iLineSlotsPR (.proj 0)))
              (pEq (one lineEndsPR ad) (one lineEndsPR (.proj 0)))))
        (inc .zero) .zero (inc .zero))
  have hq : ∀ x : M, at2 q x F0 = Z ↔
      (iLineCheckM x F0 = O →
        at2 checkPR (anchorM x F0) F0 = O ∧
        slotsM (anchorM x F0) F0 = iLineSlotsM x ∧
        lineEndsM (anchorM x F0) = lineEndsM x) := by
    intro x; unfold at2 q
    have hp0 : push x (push F0 Fin.elim0) 0 = x := rfl
    have hp1 : push x (push F0 Fin.elim0) 1 = F0 := rfl
    rw [chooseE]
    by_cases h1 : iLineCheckM x F0 = O
    · rw [eqIfSame _ _ _ _ _ (by rw [twoE, Equations.proj, Equations.proj, hp0, hp1, incE, Equations.zero]; exact h1),
        incE, Equations.zero, condS]
      by_cases h2 : at2 checkPR (anchorM x F0) F0 = O ∧
          slotsM (anchorM x F0) F0 = iLineSlotsM x ∧
          lineEndsM (anchorM x F0) = lineEndsM x
      · rw [eqIfSame _ _ _ _ _ (by
          simp only [pAndE, pEqE, twoE, oneE, Equations.proj, hp0, hp1, incE, Equations.zero]
          exact ite_one_iff.mpr ⟨h2.1, ite_one_iff.mpr ⟨ite_eq_left h2.2.1, ite_eq_left h2.2.2⟩⟩),
          Equations.zero]
        exact ⟨fun _ _ => h2, fun _ => rfl⟩
      · rw [eqIfDiff _ _ _ _ _ (by
          simp only [pAndE, pEqE, twoE, oneE, Equations.proj, hp0, hp1, incE, Equations.zero]
          intro he; change _ = O at he; simp only [ite_one_iff] at he; exact h2 he), incE, Equations.zero]
        exact ⟨fun e => False.elim (Equations.nz Z e), fun f => False.elim (h2 (f h1))⟩
    · rw [eqIfDiff _ _ _ _ _ (by rw [twoE, Equations.proj, Equations.proj, hp0, hp1, incE, Equations.zero]; exact h1),
        Equations.zero, condZ]
      exact ⟨fun _ h => False.elim (h1 h), fun _ => rfl⟩
  have hall := strong_induction q F0 (fun x ih => by
    rw [hq]; intro hx
    have hc := iLineCheckM_rec x F0; have hs := iLineSlotsM_rec x
    have he := lineEndsM_rec x; have ha := anchorM_rec x F0
    dsimp only at hc hs he ha
    rw [hc] at hx
    by_cases c0 : fieldM x 0 = lit 0
    · rw [ite_eq_left c0] at hx hs he ha
      simp only [ite_one_iff] at hx
      rw [ha]; refine ⟨?_, ?_, ?_⟩
      · rw [check_tag0 (hypM _ _ _) _ (by rw [hypM, fieldM_node3_0]), HypOK, pick_exact, hypM,
          fieldM_node3_3, fieldM_node3_1, fieldM_node3_2]
        exact ⟨Equations.nz _, hx⟩
      · rw [slots_rec, pick_exact, hypM, fieldM_node3_0]; peel_tag; exact hs.symm
      · rw [lineEndsM_rec, hypM, fieldM_node3_0, fieldM_node3_1, fieldM_node3_2]; peel_tag; exact he.symm
    rw [ite_eq_right c0] at hx hs he ha
    have hnz : x ≠ Z := fun ez => c0 (by rw [ez, fieldM_Z, lit_zero])
    have ih1 := (hq _).mp (ih _ (fieldM_lt_any hnz 1))
    have ih2 := (hq _).mp (ih _ (fieldM_lt_any hnz 2))
    have ih3 := (hq _).mp (ih _ (fieldM_lt_any hnz 3))
    by_cases c1 : fieldM x 0 = lit 1
    · rw [ite_eq_left c1] at he ha; rw [c1] at hs; peel_tag at hs
      rw [ha]; refine ⟨?_, ?_, ?_⟩
      · rw [check_split, lineCheckM_rec, marked_rec, fieldM_node1_0]; peel_tag; exact ⟨rfl, rfl⟩
      · rw [slots_rec, fieldM_node1_0]; peel_tag; exact hs.symm
      · rw [lineEndsM_rec, fieldM_node1_0, fieldM_node1_1]; peel_tag; exact he.symm
    rw [ite_eq_right c1] at hx he ha
    by_cases c2 : fieldM x 0 = lit 2
    · rw [ite_eq_left c2] at hx hs he ha
      obtain ⟨a1, s1, e1⟩ := ih1 hx; rw [check_split] at a1
      rw [ha]; refine ⟨?_, ?_, ?_⟩
      · rw [check_split, lineCheckM_rec, marked_rec, fieldM_node1_0, fieldM_node1_1]; peel_tag; exact a1
      · rw [slots_rec, fieldM_node1_0, fieldM_node1_1]; peel_tag; rw [s1, hs]
      · rw [lineEndsM_rec, fieldM_node1_0, fieldM_node1_1]; peel_tag; rw [e1, he]
    rw [ite_eq_right c2] at hx hs he ha
    by_cases c3 : fieldM x 0 = lit 3
    · rw [ite_eq_left c3] at hx hs he ha
      simp only [ite_one_iff] at hx; obtain ⟨h1, h2, hmid⟩ := hx
      obtain ⟨a1, s1, e1⟩ := ih1 h1; rw [check_split] at a1; obtain ⟨a2, s2, e2⟩ := ih2 h2; rw [check_split] at a2
      rw [ha]; refine ⟨?_, ?_, ?_⟩
      · rw [check_split, lineCheckM_rec, marked_rec, fieldM_node2_0, fieldM_node2_1, fieldM_node2_2]; peel_tag
        exact ⟨ite_one_iff.mpr ⟨a1.1, ite_one_iff.mpr ⟨a2.1, ite_eq_left (by rw [e1, e2, hmid])⟩⟩,
          ite_one_iff.mpr ⟨a1.2, a2.2⟩⟩
      · rw [slots_rec, fieldM_node2_0, fieldM_node2_1, fieldM_node2_2]; peel_tag; rw [s1, s2, hs]
      · rw [lineEndsM_rec, fieldM_node2_0, fieldM_node2_1, fieldM_node2_2]; peel_tag; rw [e1, e2, he]
    rw [ite_eq_right c3] at hx hs he ha
    by_cases c4 : fieldM x 0 = lit 4
    · rw [ite_eq_left c4] at hx hs he ha
      obtain ⟨a1, s1, e1⟩ := ih1 hx; rw [check_split] at a1
      rw [ha]; refine ⟨?_, ?_, ?_⟩
      · rw [check_split, lineCheckM_rec, marked_rec, fieldM_node1_0, fieldM_node1_1]; peel_tag; exact a1
      · rw [slots_rec, fieldM_node1_0, fieldM_node1_1]; peel_tag; rw [s1, hs]
      · rw [lineEndsM_rec, fieldM_node1_0, fieldM_node1_1]; peel_tag; rw [e1, he]
    rw [ite_eq_right c4] at hx hs he ha
    by_cases c5 : fieldM x 0 = lit 5
    · rw [ite_eq_left c5] at hx hs he ha
      obtain ⟨h1, h2⟩ := ite_one_iff.mp hx
      obtain ⟨a1, s1, e1⟩ := ih1 h1; rw [check_split] at a1; obtain ⟨a2, s2, e2⟩ := ih2 h2; rw [check_split] at a2
      rw [ha]; refine ⟨?_, ?_, ?_⟩
      · rw [check_split, lineCheckM_rec, marked_rec, fieldM_node2_0, fieldM_node2_1, fieldM_node2_2]; peel_tag
        exact ⟨ite_one_iff.mpr ⟨a1.1, a2.1⟩, ite_one_iff.mpr ⟨a1.2, a2.2⟩⟩
      · rw [slots_rec, fieldM_node2_0, fieldM_node2_1, fieldM_node2_2]; peel_tag; rw [s1, s2, hs]
      · rw [lineEndsM_rec, fieldM_node2_0, fieldM_node2_1, fieldM_node2_2]; peel_tag; rw [e1, e2, he]
    rw [ite_eq_right c5] at hx hs he ha
    by_cases c6 : fieldM x 0 = lit 6
    · rw [ite_eq_left c6] at hx hs he ha
      obtain ⟨h1, h2⟩ := ite_one_iff.mp hx
      obtain ⟨a1, s1, e1⟩ := ih1 h1; rw [check_split] at a1; obtain ⟨a2, s2, e2⟩ := ih2 h2; rw [check_split] at a2
      rw [ha]; refine ⟨?_, ?_, ?_⟩
      · rw [check_split, lineCheckM_rec, marked_rec, fieldM_node2_0, fieldM_node2_1, fieldM_node2_2]; peel_tag
        exact ⟨ite_one_iff.mpr ⟨a1.1, a2.1⟩, ite_one_iff.mpr ⟨a1.2, a2.2⟩⟩
      · rw [slots_rec, fieldM_node2_0, fieldM_node2_1, fieldM_node2_2]; peel_tag; rw [s1, s2, hs]
      · rw [lineEndsM_rec, fieldM_node2_0, fieldM_node2_1, fieldM_node2_2]; peel_tag; rw [e1, e2, he]
    rw [ite_eq_right c6] at hx hs he ha
    by_cases c7 : fieldM x 0 = lit 7
    · rw [ite_eq_left c7] at hx hs he ha
      simp only [ite_one_iff] at hx; obtain ⟨h3, he3⟩ := hx
      obtain ⟨a3, s3, e3⟩ := ih3 h3; rw [check_split] at a3
      rw [ha]; refine ⟨?_, ?_, ?_⟩
      · rw [check_split, lineCheckM_rec, marked_rec, fieldM_node3_0, fieldM_node3_1, fieldM_node3_2, fieldM_node3_3]; peel_tag
        exact ⟨ite_one_iff.mpr ⟨a3.1, ite_eq_left (by rw [e3, he3])⟩, a3.2⟩
      · rw [slots_rec, fieldM_node3_0, fieldM_node3_3]; peel_tag; rw [s3, hs]
      · rw [lineEndsM_rec, fieldM_node3_0, fieldM_node3_1, fieldM_node3_2]; peel_tag; exact he.symm
    rw [ite_eq_right c7] at hx hs he ha
    by_cases c8 : fieldM x 0 = lit 8
    · rw [ite_eq_left c8] at he ha
      rw [ha]; refine ⟨?_, ?_, ?_⟩
      · rw [check_split, lineCheckM_rec, marked_rec, fieldM_node1_0]; peel_tag; exact ⟨rfl, rfl⟩
      · rw [slots_rec, fieldM_node1_0]; peel_tag; exact hs.symm
      · rw [lineEndsM_rec, fieldM_node1_0, fieldM_node1_1]; peel_tag; exact he.symm
    rw [ite_eq_right c8] at hx he ha
    by_cases c9 : fieldM x 0 = lit 9
    · rw [ite_eq_left c9] at he ha
      rw [ha]; refine ⟨?_, ?_, ?_⟩
      · rw [check_split, lineCheckM_rec, marked_rec, fieldM_node2_0]; peel_tag; exact ⟨rfl, rfl⟩
      · rw [slots_rec, fieldM_node2_0]; peel_tag; exact hs.symm
      · rw [lineEndsM_rec, fieldM_node2_0, fieldM_node2_1, fieldM_node2_2]; peel_tag; exact he.symm
    rw [ite_eq_right c9] at hx he ha
    by_cases c10 : fieldM x 0 = lit 10
    · rw [ite_eq_left c10] at he ha
      rw [ha]; refine ⟨?_, ?_, ?_⟩
      · rw [check_split, lineCheckM_rec, marked_rec, fieldM_node1_0]; peel_tag; exact ⟨rfl, rfl⟩
      · rw [slots_rec, fieldM_node1_0]; peel_tag; exact hs.symm
      · rw [lineEndsM_rec, fieldM_node1_0, fieldM_node1_1]; peel_tag; exact he.symm
    rw [ite_eq_right c10] at hx he ha
    by_cases c11 : fieldM x 0 = lit 11
    · rw [ite_eq_left c11] at he ha
      rw [ha]; refine ⟨?_, ?_, ?_⟩
      · rw [check_split, lineCheckM_rec, marked_rec, fieldM_node2_0]; peel_tag; exact ⟨rfl, rfl⟩
      · rw [slots_rec, fieldM_node2_0]; peel_tag; exact hs.symm
      · rw [lineEndsM_rec, fieldM_node2_0, fieldM_node2_1, fieldM_node2_2]; peel_tag; exact he.symm
    rw [ite_eq_right c11] at hx; exact False.elim (zeroNeOne hx)) d
  exact (hq d).mp hall hok

/-- Adapt just the two instructions carrying pending lines. -/
def expandPR : PR 2 :=
  let ins := treeCodeExpandPR
  let arg := field ins 1
  let line := two anchorPR (field ins 2) (.proj 1)
  matchTag ins 12 (pNode2 12 arg line)
    (matchTag ins 13 (pNode2 13 arg line) ins)

theorem expand_eval (c F : M) :
    let ins := at2 treeCodeExpandPR c F
    let arg := fieldM ins 1
    let line := anchorM (fieldM ins 2) F
    at2 expandPR c F =
      if fieldM ins 0 = lit 12 then node2M 12 arg line
      else if fieldM ins 0 = lit 13 then node2M 13 arg line
      else ins := by
  intro ins arg line
  unfold at2 expandPR
  simp only [pMatchIte, pNode2E, fieldE, twoE, Equations.proj]
  rfl

open StockIndexedUnifiedPRRawRoles (lenPR)

/-- Same plan and successor codes as tree_expand_sound, with the
runtime's bounded occurrence check and exact slot list on tags 12 and 13. -/
theorem expand_sound {c F : M} (hok : at2 treeCodeOkPR c F = O) :
    let ins := at2 expandPR c F
    let tag := fieldM ins 0
    let p := at1 treeCodePlanPR c
    (tag = lit 2 ∧
      let i := fieldM ins 1; let a := fieldM ins 2; let b := fieldM ins 3; let c' := fieldM ins 4
      i <ₚ at1 lenPR F ∧ valAtM i F = sPosM (eConjM a b) ∧
      at2 treeCodeOkPR c' (consN (sPosM a) (consN (sPosM b) F)) = O ∧
      p = splitAtM i (at1 treeCodePlanPR c')) ∨
    (tag = lit 3 ∧
      let i := fieldM ins 1; let a := fieldM ins 2; let b := fieldM ins 3
      let cL := fieldM ins 4; let cR := fieldM ins 5
      i <ₚ at1 lenPR F ∧ valAtM i F = sNegM (eConjM a b) ∧
      at2 treeCodeOkPR cL (consN (sNegM a) F) = O ∧ at2 treeCodeOkPR cR (consN (sNegM b) F) = O ∧
      p = offerM i (at1 treeCodePlanPR cL) (at1 treeCodePlanPR cR)) ∨
    (tag = lit 4 ∧
      let i := fieldM ins 1; let s := fieldM ins 2; let a := fieldM ins 3
      let n := fieldM ins 4; let c' := fieldM ins 5
      i <ₚ at1 lenPR F ∧ valAtM i F = sNegM (eAllM s a) ∧
      at2 freshOkPR (pairN s n) (pairN a F) = O ∧
      at2 treeCodeOkPR c' (consN (sNegM (plugM (ePM s n) Z a)) F) = O ∧
      p = familyM i (at1 treeCodePlanPR c')) ∨
    (tag = lit 5 ∧
      let i := fieldM ins 1; let a := fieldM ins 2; let c' := fieldM ins 3
      i <ₚ at1 lenPR F ∧ valAtM i F = sPosM (eNegM a) ∧
      at2 treeCodeOkPR c' (consN (sNegM a) F) = O ∧
      p = extendM i denyOutM (at1 treeCodePlanPR c')) ∨
    (tag = lit 6 ∧
      let i := fieldM ins 1; let a := fieldM ins 2; let c' := fieldM ins 3
      i <ₚ at1 lenPR F ∧ valAtM i F = sNegM (eNegM a) ∧
      at2 treeCodeOkPR c' (consN (sPosM a) F) = O ∧
      p = extendM i affirmOutM (at1 treeCodePlanPR c')) ∨
    (tag = lit 7 ∧
      let i := fieldM ins 1; let s := fieldM ins 2; let a := fieldM ins 3
      let t := fieldM ins 4; let c' := fieldM ins 5
      i <ₚ at1 lenPR F ∧ valAtM i F = sPosM (eAllM s a) ∧
      at2 termOkPR s t = O ∧
      at2 treeCodeOkPR c' (consN (sPosM (plugM t Z a)) F) = O ∧
      p = extendM i selectBodyM (at1 treeCodePlanPR c')) ∨
    (tag = lit 8 ∧
      let i := fieldM ins 1; let s := fieldM ins 2; let a := fieldM ins 3
      let t := fieldM ins 4; let c' := fieldM ins 5
      i <ₚ at1 lenPR F ∧ valAtM i F = sPosM (eApM (eAbsM s a) t) ∧
      at2 treeCodeOkPR c' (consN (sPosM (plugM t Z a)) F) = O ∧
      p = aliasAtM i (at1 treeCodePlanPR c')) ∨
    (tag = lit 9 ∧
      let i := fieldM ins 1; let s := fieldM ins 2; let a := fieldM ins 3
      let t := fieldM ins 4; let c' := fieldM ins 5
      i <ₚ at1 lenPR F ∧ valAtM i F = sNegM (eApM (eAbsM s a) t) ∧
      at2 treeCodeOkPR c' (consN (sNegM (plugM t Z a)) F) = O ∧
      p = aliasAtM i (at1 treeCodePlanPR c')) ∨
    (tag = lit 10 ∧
      let i := fieldM ins 1
      i <ₚ at1 lenPR F ∧ valAtM i F = sPosM eBotM ∧ p = haltAtM i) ∨
    (tag = lit 11 ∧
      let i := fieldM ins 1; let j := fieldM ins 2; let a := fieldM ins 3
      i <ₚ at1 lenPR F ∧ j <ₚ at1 lenPR F ∧
      valAtM i F = sPosM a ∧ valAtM j F = sNegM a ∧ p = linkM i j) ∨
    (tag = lit 12 ∧
      let i := fieldM ins 1; let d := fieldM ins 2
      i <ₚ at1 lenPR F ∧ at2 checkPR d F = O ∧
      valAtM i F = sNegM (eEqM (Aperture.PRA.F (lineEndsM d)) (G (lineEndsM d))) ∧
      p = chargeLineM (slotsM d F) (argOneM useLineM (argSlotM i))) ∨
    (tag = lit 13 ∧
      let x := fieldM ins 1; let d := fieldM ins 2
      at2 checkPR d F = O ∧ lineEndsM d = pairN (eSuccM x) eZeroM ∧
      p = chargeLineM (slotsM d F) (argOneM planStopM argUnitM)) ∨
    (tag = lit 14 ∧
      let c' := fieldM ins 1
      at2 treeCodeOkPR c' F = O ∧ p = planReserveM (at1 treeCodePlanPR c')) := by
  have h := tree_expand_sound hok
  dsimp only at h
  rw [expand_eval]
  by_cases h12 : fieldM (at2 treeCodeExpandPR c F) 0 = lit 12
  · rw [ite_eq_left h12]
    rw [h12] at h
    simp only [fieldM_node2_0, fieldM_node2_1, fieldM_node2_2]
    simp [lit_eq_iff] at h ⊢
    obtain ⟨fit, ok, sign, price⟩ := h
    obtain ⟨valid, slots, ends⟩ := anchorM_sound ok
    rw [slots, ends]
    exact ⟨fit, valid, sign, price⟩
  rw [ite_eq_right h12]
  by_cases h13 : fieldM (at2 treeCodeExpandPR c F) 0 = lit 13
  · rw [ite_eq_left h13]
    rw [h13] at h
    simp only [fieldM_node2_0, fieldM_node2_1, fieldM_node2_2]
    simp [lit_eq_iff] at h ⊢
    obtain ⟨ok, endpoints, price⟩ := h
    obtain ⟨valid, slots, ends⟩ := anchorM_sound ok
    rw [slots, ends]
    exact ⟨valid, endpoints, price⟩
  rw [ite_eq_right h13]
  simp only [h12, h13, false_and, false_or] at h ⊢
  exact h

end StockSponsor.PRA.Anchored

#print axioms StockSponsor.PRA.Anchored.anchorM_sound
#print axioms StockSponsor.PRA.Anchored.expand_eval
#print axioms StockSponsor.PRA.Anchored.expand_sound
