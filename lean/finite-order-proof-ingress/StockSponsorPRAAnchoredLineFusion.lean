import StockSponsorPRAAnchoredLinePaint

/-! Exact arithmetic charge roster before and after nominal paint, and
agreement with the initial unindexed quote before painting. Draft. -/
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace StockSponsor.PRA.Anchored
open Aperture.Bridge (PR)
open Aperture.Code (one two first second)
open Aperture.PRA

attribute [local instance] Classical.propDecidable

variable {M : Type} [Ops M] [Model M]

/-- The scope, old frame and painted frame are fixed PR data in this
induction. No quantifier over semantic maps occurs in its matrix. -/
theorem slots_under_paint (f : PR 2) (rho F D : M) (d : M) :
    slotsM (paintM f d rho) D = slotsM d F := by
  let cfg := pairN rho (pairN F D)
  let L : PR 2 := two slotsPR
    (two (paintPR f) (.proj 0) (one Aperture.Code.first (.proj 1))) (one Aperture.Code.second (one Aperture.Code.second (.proj 1)))
  let R : PR 2 := two slotsPR (.proj 0) (one Aperture.Code.first (one Aperture.Code.second (.proj 1)))
  have eL (c : M) : at2 L c cfg = slotsM (paintM f c rho) D := by
    unfold at2 L
    simp only [twoE,Equations.proj,oneE,fE,gE]
    change at2 slotsPR (at2 (paintPR f) c (Aperture.PRA.F cfg)) (G (G cfg)) = _
    simp only [cfg,fstPair,sndPair] <;> rfl
  have eR (c : M) : at2 R c cfg = slotsM c F := by
    unfold at2 R
    simp only [twoE,Equations.proj,oneE,fE,gE]
    change at2 slotsPR c (Aperture.PRA.F (G cfg)) = _
    simp only [cfg,fstPair,sndPair] <;> rfl
  rw [← eL,← eR]
  refine strong_induction_eq L R cfg (fun c ih => ?_) d
  rw [eL,eR]
  have pp := paint_rec f c rho
  have pp0 := slots_rec c F
  dsimp only at pp pp0
  rw [pp,pp0]
  by_cases h0 : fieldM c 0 = lit 0
  · rw [ite_eq_left h0,ite_eq_left h0,slots_rec]
    simp only [fieldM_node3_0,ite_true,pick_model,fieldM_node3_3]
  have small : c ≠ Z := nz_of_field0_ne_zero (by rwa [lit_zero] at h0)
  have hA := ih (fieldM c 1) (fieldM_lt_any small 1)
  have hB := ih (fieldM c 2) (fieldM_lt_any small 2)
  have hC := ih (fieldM c 3) (fieldM_lt_any small 3)
  rw [eL,eR] at hA hB hC
  by_cases h1 : fieldM c 0 = lit 1
  · simp only [h0,h1,
      ite_eq_right (lit_ne (by decide : 1 ≠ 0)),ite_true,ite_false]
    rw [slots_rec]
    simp only [fieldM_node1_0,ite_eq_right (lit_ne (by decide : 1 ≠ 0)),
      ite_eq_right (lit_ne (by decide : 1 ≠ 2)),
      ite_eq_right (lit_ne (by decide : 1 ≠ 3)),
      ite_eq_right (lit_ne (by decide : 1 ≠ 4)),
      ite_eq_right (lit_ne (by decide : 1 ≠ 5)),
      ite_eq_right (lit_ne (by decide : 1 ≠ 6)),
      ite_eq_right (lit_ne (by decide : 1 ≠ 7)),ite_true]
  by_cases h2 : fieldM c 0 = lit 2
  · simp only [h0,h1,h2,
      ite_eq_right (lit_ne (by decide : 2 ≠ 0)),
      ite_eq_right (lit_ne (by decide : 2 ≠ 1)),ite_true,ite_false]
    rw [slots_rec]
    simp only [fieldM_node1_0,ite_eq_right (lit_ne (by decide : 2 ≠ 0)),
      ite_eq_right (lit_ne (by decide : 2 ≠ 3)),
      ite_eq_right (lit_ne (by decide : 2 ≠ 4)),
      ite_eq_right (lit_ne (by decide : 2 ≠ 5)),
      ite_eq_right (lit_ne (by decide : 2 ≠ 6)),
      ite_eq_right (lit_ne (by decide : 2 ≠ 7)),fieldM_node1_1,hA,ite_true]
  by_cases h3 : fieldM c 0 = lit 3
  · simp only [h0,h1,h2,h3,
      ite_eq_right (lit_ne (by decide : 3 ≠ 0)),
      ite_eq_right (lit_ne (by decide : 3 ≠ 1)),
      ite_eq_right (lit_ne (by decide : 3 ≠ 2)),ite_true,ite_false]
    rw [slots_rec]
    simp only [fieldM_node2_0,ite_eq_right (lit_ne (by decide : 3 ≠ 0)),
      ite_eq_right (lit_ne (by decide : 3 ≠ 2)),
      ite_eq_right (lit_ne (by decide : 3 ≠ 4)),
      ite_eq_right (lit_ne (by decide : 3 ≠ 5)),
      ite_eq_right (lit_ne (by decide : 3 ≠ 6)),
      ite_eq_right (lit_ne (by decide : 3 ≠ 7)),fieldM_node2_1,fieldM_node2_2,hA,hB,ite_true]
  by_cases h4 : fieldM c 0 = lit 4
  · simp only [h0,h1,h2,h3,h4,
      ite_eq_right (lit_ne (by decide : 4 ≠ 0)),
      ite_eq_right (lit_ne (by decide : 4 ≠ 1)),
      ite_eq_right (lit_ne (by decide : 4 ≠ 2)),
      ite_eq_right (lit_ne (by decide : 4 ≠ 3)),ite_true,ite_false]
    rw [slots_rec]
    simp only [fieldM_node1_0,ite_eq_right (lit_ne (by decide : 4 ≠ 0)),
      ite_eq_right (lit_ne (by decide : 4 ≠ 2)),
      ite_eq_right (lit_ne (by decide : 4 ≠ 3)),
      ite_eq_right (lit_ne (by decide : 4 ≠ 5)),
      ite_eq_right (lit_ne (by decide : 4 ≠ 6)),
      ite_eq_right (lit_ne (by decide : 4 ≠ 7)),fieldM_node1_1,hA,ite_true]
  by_cases h5 : fieldM c 0 = lit 5
  · simp only [h0,h1,h2,h3,h4,h5,
      ite_eq_right (lit_ne (by decide : 5 ≠ 0)),
      ite_eq_right (lit_ne (by decide : 5 ≠ 1)),
      ite_eq_right (lit_ne (by decide : 5 ≠ 2)),
      ite_eq_right (lit_ne (by decide : 5 ≠ 3)),
      ite_eq_right (lit_ne (by decide : 5 ≠ 4)),ite_true,ite_false]
    rw [slots_rec]
    simp only [fieldM_node2_0,ite_eq_right (lit_ne (by decide : 5 ≠ 0)),
      ite_eq_right (lit_ne (by decide : 5 ≠ 2)),
      ite_eq_right (lit_ne (by decide : 5 ≠ 3)),
      ite_eq_right (lit_ne (by decide : 5 ≠ 4)),
      ite_eq_right (lit_ne (by decide : 5 ≠ 6)),
      ite_eq_right (lit_ne (by decide : 5 ≠ 7)),fieldM_node2_1,fieldM_node2_2,hA,hB,ite_true]
  by_cases h6 : fieldM c 0 = lit 6
  · simp only [h0,h1,h2,h3,h4,h5,h6,
      ite_eq_right (lit_ne (by decide : 6 ≠ 0)),
      ite_eq_right (lit_ne (by decide : 6 ≠ 1)),
      ite_eq_right (lit_ne (by decide : 6 ≠ 2)),
      ite_eq_right (lit_ne (by decide : 6 ≠ 3)),
      ite_eq_right (lit_ne (by decide : 6 ≠ 4)),
      ite_eq_right (lit_ne (by decide : 6 ≠ 5)),ite_true,ite_false]
    rw [slots_rec]
    simp only [fieldM_node2_0,ite_eq_right (lit_ne (by decide : 6 ≠ 0)),
      ite_eq_right (lit_ne (by decide : 6 ≠ 2)),
      ite_eq_right (lit_ne (by decide : 6 ≠ 3)),
      ite_eq_right (lit_ne (by decide : 6 ≠ 4)),
      ite_eq_right (lit_ne (by decide : 6 ≠ 5)),
      ite_eq_right (lit_ne (by decide : 6 ≠ 7)),fieldM_node2_1,fieldM_node2_2,hA,hB,ite_true]
  by_cases h7 : fieldM c 0 = lit 7
  · simp only [h0,h1,h2,h3,h4,h5,h6,h7,
      ite_eq_right (lit_ne (by decide : 7 ≠ 0)),
      ite_eq_right (lit_ne (by decide : 7 ≠ 1)),
      ite_eq_right (lit_ne (by decide : 7 ≠ 2)),
      ite_eq_right (lit_ne (by decide : 7 ≠ 3)),
      ite_eq_right (lit_ne (by decide : 7 ≠ 4)),
      ite_eq_right (lit_ne (by decide : 7 ≠ 5)),
      ite_eq_right (lit_ne (by decide : 7 ≠ 6)),ite_true,ite_false]
    rw [slots_rec]
    simp only [fieldM_node3_0,ite_eq_right (lit_ne (by decide : 7 ≠ 0)),
      ite_eq_right (lit_ne (by decide : 7 ≠ 2)),
      ite_eq_right (lit_ne (by decide : 7 ≠ 3)),
      ite_eq_right (lit_ne (by decide : 7 ≠ 4)),
      ite_eq_right (lit_ne (by decide : 7 ≠ 5)),
      ite_eq_right (lit_ne (by decide : 7 ≠ 6)),fieldM_node3_3,hC,ite_true]
  by_cases h8 : fieldM c 0 = lit 8
  · simp only [h0,h1,h2,h3,h4,h5,h6,h7,h8,
      ite_eq_right (lit_ne (by decide : 8 ≠ 0)),
      ite_eq_right (lit_ne (by decide : 8 ≠ 1)),
      ite_eq_right (lit_ne (by decide : 8 ≠ 2)),
      ite_eq_right (lit_ne (by decide : 8 ≠ 3)),
      ite_eq_right (lit_ne (by decide : 8 ≠ 4)),
      ite_eq_right (lit_ne (by decide : 8 ≠ 5)),
      ite_eq_right (lit_ne (by decide : 8 ≠ 6)),
      ite_eq_right (lit_ne (by decide : 8 ≠ 7)),ite_true,ite_false]
    rw [slots_rec]
    simp only [fieldM_node1_0,ite_eq_right (lit_ne (by decide : 8 ≠ 0)),
      ite_eq_right (lit_ne (by decide : 8 ≠ 2)),
      ite_eq_right (lit_ne (by decide : 8 ≠ 3)),
      ite_eq_right (lit_ne (by decide : 8 ≠ 4)),
      ite_eq_right (lit_ne (by decide : 8 ≠ 5)),
      ite_eq_right (lit_ne (by decide : 8 ≠ 6)),
      ite_eq_right (lit_ne (by decide : 8 ≠ 7)),ite_true]
  by_cases h9 : fieldM c 0 = lit 9
  · simp only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,
      ite_eq_right (lit_ne (by decide : 9 ≠ 0)),
      ite_eq_right (lit_ne (by decide : 9 ≠ 1)),
      ite_eq_right (lit_ne (by decide : 9 ≠ 2)),
      ite_eq_right (lit_ne (by decide : 9 ≠ 3)),
      ite_eq_right (lit_ne (by decide : 9 ≠ 4)),
      ite_eq_right (lit_ne (by decide : 9 ≠ 5)),
      ite_eq_right (lit_ne (by decide : 9 ≠ 6)),
      ite_eq_right (lit_ne (by decide : 9 ≠ 7)),
      ite_eq_right (lit_ne (by decide : 9 ≠ 8)),ite_true,ite_false]
    rw [slots_rec]
    simp only [fieldM_node2_0,ite_eq_right (lit_ne (by decide : 9 ≠ 0)),
      ite_eq_right (lit_ne (by decide : 9 ≠ 2)),
      ite_eq_right (lit_ne (by decide : 9 ≠ 3)),
      ite_eq_right (lit_ne (by decide : 9 ≠ 4)),
      ite_eq_right (lit_ne (by decide : 9 ≠ 5)),
      ite_eq_right (lit_ne (by decide : 9 ≠ 6)),
      ite_eq_right (lit_ne (by decide : 9 ≠ 7)),ite_true]
  by_cases h10 : fieldM c 0 = lit 10
  · simp only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,
      ite_eq_right (lit_ne (by decide : 10 ≠ 0)),
      ite_eq_right (lit_ne (by decide : 10 ≠ 1)),
      ite_eq_right (lit_ne (by decide : 10 ≠ 2)),
      ite_eq_right (lit_ne (by decide : 10 ≠ 3)),
      ite_eq_right (lit_ne (by decide : 10 ≠ 4)),
      ite_eq_right (lit_ne (by decide : 10 ≠ 5)),
      ite_eq_right (lit_ne (by decide : 10 ≠ 6)),
      ite_eq_right (lit_ne (by decide : 10 ≠ 7)),
      ite_eq_right (lit_ne (by decide : 10 ≠ 8)),
      ite_eq_right (lit_ne (by decide : 10 ≠ 9)),ite_true,ite_false]
    rw [slots_rec]
    simp only [fieldM_node1_0,ite_eq_right (lit_ne (by decide : 10 ≠ 0)),
      ite_eq_right (lit_ne (by decide : 10 ≠ 2)),
      ite_eq_right (lit_ne (by decide : 10 ≠ 3)),
      ite_eq_right (lit_ne (by decide : 10 ≠ 4)),
      ite_eq_right (lit_ne (by decide : 10 ≠ 5)),
      ite_eq_right (lit_ne (by decide : 10 ≠ 6)),
      ite_eq_right (lit_ne (by decide : 10 ≠ 7)),ite_true]
  by_cases h11 : fieldM c 0 = lit 11
  · simp only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,
      ite_eq_right (lit_ne (by decide : 11 ≠ 0)),
      ite_eq_right (lit_ne (by decide : 11 ≠ 1)),
      ite_eq_right (lit_ne (by decide : 11 ≠ 2)),
      ite_eq_right (lit_ne (by decide : 11 ≠ 3)),
      ite_eq_right (lit_ne (by decide : 11 ≠ 4)),
      ite_eq_right (lit_ne (by decide : 11 ≠ 5)),
      ite_eq_right (lit_ne (by decide : 11 ≠ 6)),
      ite_eq_right (lit_ne (by decide : 11 ≠ 7)),
      ite_eq_right (lit_ne (by decide : 11 ≠ 8)),
      ite_eq_right (lit_ne (by decide : 11 ≠ 9)),
      ite_eq_right (lit_ne (by decide : 11 ≠ 10)),ite_true,ite_false]
    rw [slots_rec]
    simp only [fieldM_node2_0,ite_eq_right (lit_ne (by decide : 11 ≠ 0)),
      ite_eq_right (lit_ne (by decide : 11 ≠ 2)),
      ite_eq_right (lit_ne (by decide : 11 ≠ 3)),
      ite_eq_right (lit_ne (by decide : 11 ≠ 4)),
      ite_eq_right (lit_ne (by decide : 11 ≠ 5)),
      ite_eq_right (lit_ne (by decide : 11 ≠ 6)),
      ite_eq_right (lit_ne (by decide : 11 ≠ 7)),ite_true]
  simp only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,ite_false]
  rw [slots_rec]
  simp only [h0,h2,h3,h4,h5,h6,h7,ite_false]

/-- The newly retained slots are byte-identical to the old first-match
quote at the original unpainted frame. The new checker and later reads
thereafter depend only on this retained roster. -/
theorem slots_after_decorate (d F : M) :
    slotsM (decorateM d F) F = lineSlotsM d F := by
  let L : PR 2 := two slotsPR (two decoratePR (.proj 0) (.proj 1)) (.proj 1)
  have eL (c : M) : at2 L c F = slotsM (decorateM c F) F := by
    unfold at2 L
    simp only [twoE,Equations.proj] <;> rfl
  rw [← eL]
  change at2 L d F = at2 lineSlotsPR d F
  refine strong_induction_eq L lineSlotsPR F (fun c ih => ?_) d
  rw [eL]
  change slotsM (decorateM c F) F = lineSlotsM c F
  have pd := decorate_rec c F
  have pb := lineSlotsM_rec c F
  dsimp only at pd pb
  rw [pd,pb]
  by_cases h0 : fieldM c 0 = lit 0
  · rw [ite_eq_left h0,ite_eq_left h0,slots_rec]
    simp only [hypM,fieldM_node3_0,ite_true,pick_model,fieldM_node3_3,predS]
  have nz : c ≠ Z := nz_of_field0_ne_zero (by rwa [lit_zero] at h0)
  have hA := ih (fieldM c 1) (fieldM_lt_any nz 1)
  have hB := ih (fieldM c 2) (fieldM_lt_any nz 2)
  have hC := ih (fieldM c 3) (fieldM_lt_any nz 3)
  rw [eL] at hA hB hC
  change slotsM (decorateM (fieldM c 1) F) F = lineSlotsM (fieldM c 1) F at hA
  change slotsM (decorateM (fieldM c 2) F) F = lineSlotsM (fieldM c 2) F at hB
  change slotsM (decorateM (fieldM c 3) F) F = lineSlotsM (fieldM c 3) F at hC
  by_cases h2 : fieldM c 0 = lit 2
  · simp only [h0,h2,
      ite_eq_right (lit_ne (by decide : 2 ≠ 0)),
      ite_eq_right (lit_ne (by decide : 2 ≠ 1)),ite_true,ite_false]
    rw [slots_rec]
    simp only [fieldM_node1_0,ite_eq_right (lit_ne (by decide : 2 ≠ 0)),
      ite_eq_right (lit_ne (by decide : 2 ≠ 3)),
      ite_eq_right (lit_ne (by decide : 2 ≠ 4)),
      ite_eq_right (lit_ne (by decide : 2 ≠ 5)),
      ite_eq_right (lit_ne (by decide : 2 ≠ 6)),
      ite_eq_right (lit_ne (by decide : 2 ≠ 7)),fieldM_node1_1,hA,ite_true]
  by_cases h3 : fieldM c 0 = lit 3
  · simp only [h0,h2,h3,
      ite_eq_right (lit_ne (by decide : 3 ≠ 0)),
      ite_eq_right (lit_ne (by decide : 3 ≠ 1)),
      ite_eq_right (lit_ne (by decide : 3 ≠ 2)),ite_true,ite_false]
    rw [slots_rec]
    simp only [fieldM_node2_0,ite_eq_right (lit_ne (by decide : 3 ≠ 0)),
      ite_eq_right (lit_ne (by decide : 3 ≠ 2)),
      ite_eq_right (lit_ne (by decide : 3 ≠ 4)),
      ite_eq_right (lit_ne (by decide : 3 ≠ 5)),
      ite_eq_right (lit_ne (by decide : 3 ≠ 6)),
      ite_eq_right (lit_ne (by decide : 3 ≠ 7)),fieldM_node2_1,fieldM_node2_2,hA,hB,ite_true]
  by_cases h4 : fieldM c 0 = lit 4
  · simp only [h0,h2,h3,h4,
      ite_eq_right (lit_ne (by decide : 4 ≠ 0)),
      ite_eq_right (lit_ne (by decide : 4 ≠ 1)),
      ite_eq_right (lit_ne (by decide : 4 ≠ 2)),
      ite_eq_right (lit_ne (by decide : 4 ≠ 3)),ite_true,ite_false]
    rw [slots_rec]
    simp only [fieldM_node1_0,ite_eq_right (lit_ne (by decide : 4 ≠ 0)),
      ite_eq_right (lit_ne (by decide : 4 ≠ 2)),
      ite_eq_right (lit_ne (by decide : 4 ≠ 3)),
      ite_eq_right (lit_ne (by decide : 4 ≠ 5)),
      ite_eq_right (lit_ne (by decide : 4 ≠ 6)),
      ite_eq_right (lit_ne (by decide : 4 ≠ 7)),fieldM_node1_1,hA,ite_true]
  by_cases h5 : fieldM c 0 = lit 5
  · simp only [h0,h2,h3,h4,h5,
      ite_eq_right (lit_ne (by decide : 5 ≠ 0)),
      ite_eq_right (lit_ne (by decide : 5 ≠ 1)),
      ite_eq_right (lit_ne (by decide : 5 ≠ 2)),
      ite_eq_right (lit_ne (by decide : 5 ≠ 3)),
      ite_eq_right (lit_ne (by decide : 5 ≠ 4)),ite_true,ite_false]
    rw [slots_rec]
    simp only [fieldM_node2_0,ite_eq_right (lit_ne (by decide : 5 ≠ 0)),
      ite_eq_right (lit_ne (by decide : 5 ≠ 2)),
      ite_eq_right (lit_ne (by decide : 5 ≠ 3)),
      ite_eq_right (lit_ne (by decide : 5 ≠ 4)),
      ite_eq_right (lit_ne (by decide : 5 ≠ 6)),
      ite_eq_right (lit_ne (by decide : 5 ≠ 7)),fieldM_node2_1,fieldM_node2_2,hA,hB,ite_true]
  by_cases h6 : fieldM c 0 = lit 6
  · simp only [h0,h2,h3,h4,h5,h6,
      ite_eq_right (lit_ne (by decide : 6 ≠ 0)),
      ite_eq_right (lit_ne (by decide : 6 ≠ 1)),
      ite_eq_right (lit_ne (by decide : 6 ≠ 2)),
      ite_eq_right (lit_ne (by decide : 6 ≠ 3)),
      ite_eq_right (lit_ne (by decide : 6 ≠ 4)),
      ite_eq_right (lit_ne (by decide : 6 ≠ 5)),ite_true,ite_false]
    rw [slots_rec]
    simp only [fieldM_node2_0,ite_eq_right (lit_ne (by decide : 6 ≠ 0)),
      ite_eq_right (lit_ne (by decide : 6 ≠ 2)),
      ite_eq_right (lit_ne (by decide : 6 ≠ 3)),
      ite_eq_right (lit_ne (by decide : 6 ≠ 4)),
      ite_eq_right (lit_ne (by decide : 6 ≠ 5)),
      ite_eq_right (lit_ne (by decide : 6 ≠ 7)),fieldM_node2_1,fieldM_node2_2,hA,hB,ite_true]
  by_cases h7 : fieldM c 0 = lit 7
  · simp only [h0,h2,h3,h4,h5,h6,h7,
      ite_eq_right (lit_ne (by decide : 7 ≠ 0)),
      ite_eq_right (lit_ne (by decide : 7 ≠ 1)),
      ite_eq_right (lit_ne (by decide : 7 ≠ 2)),
      ite_eq_right (lit_ne (by decide : 7 ≠ 3)),
      ite_eq_right (lit_ne (by decide : 7 ≠ 4)),
      ite_eq_right (lit_ne (by decide : 7 ≠ 5)),
      ite_eq_right (lit_ne (by decide : 7 ≠ 6)),ite_true,ite_false]
    rw [slots_rec]
    simp only [fieldM_node3_0,ite_eq_right (lit_ne (by decide : 7 ≠ 0)),
      ite_eq_right (lit_ne (by decide : 7 ≠ 2)),
      ite_eq_right (lit_ne (by decide : 7 ≠ 3)),
      ite_eq_right (lit_ne (by decide : 7 ≠ 4)),
      ite_eq_right (lit_ne (by decide : 7 ≠ 5)),
      ite_eq_right (lit_ne (by decide : 7 ≠ 6)),fieldM_node3_3,hC,ite_true]
  simp only [h0,h2,h3,h4,h5,h6,h7,ite_false]
  rw [slots_rec]
  simp only [h0,h2,h3,h4,h5,h6,h7,ite_false]

end StockSponsor.PRA.Anchored
#print axioms StockSponsor.PRA.Anchored.slots_under_paint
#print axioms StockSponsor.PRA.Anchored.slots_after_decorate

