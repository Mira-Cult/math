import StockSponsorPRAAnchoredCheck
import StockSponsorPRAAnchoredLineFusion
import StockD4CodeClashSpecialization

/-!
**Search terms** · arbitrary anchored arithmetic specialization | clash | impossible |
line endpoints | slot preservation | signed equality | D4 tags 12 and 13

Use the joint induction of iLineCheckM_paintLineM with check_rec. Here the
hypothesis carries a nonzero successor and lookup uses its predecessor.
The output is checked against the runtime's actual frame and line paints.
-/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.PRA.Anchored
open Aperture.Bridge (PR)
open Aperture.Code (one two inc chooseZero eqIf pair)
open Aperture.PRA
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Model M]

theorem same_frame : frameAtPR = paintBrPR := rfl
theorem same_line : specializeLinePR = paintLinePR := rfl

local macro "peel_tag" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| repeat first
    | rw [ite_eq_left (rfl : (lit _ : _) = lit _)] $(loc)?
    | rw [ite_eq_right (lit_ne (by decide))] $(loc)?)

theorem check_paint (ρ d F : M) (hok : at2 checkPR d F = O) :
    at2 checkPR (paintLineM ρ d) (paintBrM ρ F) = O ∧
    lineEndsM (paintLineM ρ d) = pairN (paintEM ρ (Aperture.PRA.F (lineEndsM d))) (paintEM ρ (G (lineEndsM d))) := by
  let cfg := pairN ρ F
  let q : PR 2 :=
    let d' := PR.proj 0
    let ρ' := one Aperture.Code.first (.proj 1)
    let F' := one Aperture.Code.second (.proj 1)
    let pd := two paintLinePR d' ρ'
    chooseZero (eqIf (two checkPR d' F') (inc .zero) (inc .zero) .zero) .zero
      (eqIf (pAnd (two checkPR pd (two paintBrPR F' ρ'))
          (pEq (one lineEndsPR pd)
            (pair (two StockIndexedUnifiedPRRawPaint.paintPR (one Aperture.Code.first (one lineEndsPR d')) ρ')
              (two StockIndexedUnifiedPRRawPaint.paintPR (one Aperture.Code.second (one lineEndsPR d')) ρ'))))
        (inc .zero) .zero (inc .zero))
  have hq : ∀ x : M, at2 q x cfg = Z ↔
      (at2 checkPR x F = O →
        at2 checkPR (paintLineM ρ x) (paintBrM ρ F) = O ∧
        lineEndsM (paintLineM ρ x) = pairN (paintEM ρ (Aperture.PRA.F (lineEndsM x))) (paintEM ρ (G (lineEndsM x)))) := by
    intro x; unfold at2 q
    have hp0 : push x (push cfg Fin.elim0) 0 = x := rfl
    have hp1 : push x (push cfg Fin.elim0) 1 = cfg := rfl
    have hρ' : eval (one Aperture.Code.first (.proj 1)) (push x (push cfg Fin.elim0)) = ρ := by
      rw [oneE, Equations.proj, hp1, fE, fstPair]
    have hF' : eval (one Aperture.Code.second (.proj 1)) (push x (push cfg Fin.elim0)) = F := by
      rw [oneE, Equations.proj, hp1, gE, sndPair]
    rw [chooseE]
    by_cases h1 : at2 checkPR x F = O
    · rw [eqIfSame _ _ _ _ _ (by rw [twoE, Equations.proj, hp0, hF', incE, Equations.zero]; exact h1),
        incE, Equations.zero, condS]
      by_cases h2 : at2 checkPR (paintLineM ρ x) (paintBrM ρ F) = O ∧
          lineEndsM (paintLineM ρ x) = pairN (paintEM ρ (Aperture.PRA.F (lineEndsM x))) (paintEM ρ (G (lineEndsM x)))
      · rw [eqIfSame _ _ _ _ _ (by
          simp only [pAndE, pEqE, twoE, oneE, pairE, Equations.proj, hp0, hρ', hF', fE, gE, incE, Equations.zero]
          exact ite_one_iff.mpr ⟨h2.1, ite_eq_left h2.2⟩), Equations.zero]
        exact ⟨fun _ _ => h2, fun _ => rfl⟩
      · rw [eqIfDiff _ _ _ _ _ (by
          simp only [pAndE, pEqE, twoE, oneE, pairE, Equations.proj, hp0, hρ', hF', fE, gE, incE, Equations.zero]
          intro he; obtain ⟨a, b⟩ := ite_one_iff.mp he; exact h2 ⟨a, ite_one_iff.mp b⟩),
          incE, Equations.zero]
        exact ⟨fun ez => False.elim (Equations.nz Z ez), fun f => False.elim (h2 (f h1))⟩
    · rw [eqIfDiff _ _ _ _ _ (by rw [twoE, Equations.proj, hp0, hF', incE, Equations.zero]; exact h1),
        Equations.zero, condZ]
      exact ⟨fun _ h => False.elim (h1 h), fun _ => rfl⟩
  have hall := strong_induction q cfg (fun x ih => by
    rw [hq]; intro hx
    have hc := check_rec x F; have he := lineEndsM_rec x; have hp := paintLineM_rec ρ x
    dsimp only at hc he hp
    rw [hc] at hx
    by_cases c0 : fieldM x 0 = lit 0
    · rw [ite_eq_left c0] at hx he hp
      rw [hp]; refine ⟨?_, ?_⟩
      · rw [check_tag0 _ _ (fieldM_node3_0 0 _ _ _)]
        unfold HypOK at hx ⊢
        simp only [pick_model, fieldM_node3_1, fieldM_node3_2, fieldM_node3_3] at hx ⊢
        refine ⟨hx.1, ?_, ?_⟩
        · rw [paintBrM_len]; exact hx.2.1
        · rw [valAtM_paintBrM ρ hx.2.1, hx.2.2, paintSignedM_pos, paintEM_eq]
      · rw [lineEndsM_rec, fieldM_node3_0, fieldM_node3_1, fieldM_node3_2]; peel_tag
        rw [he, fstPair, sndPair]
    rw [ite_eq_right c0] at hx he hp
    have hnz : x ≠ Z := fun ez => c0 (by rw [ez, fieldM_Z, lit_zero])
    have ih1 := (hq _).mp (ih _ (fieldM_lt_any hnz 1))
    have ih2 := (hq _).mp (ih _ (fieldM_lt_any hnz 2))
    have ih3 := (hq _).mp (ih _ (fieldM_lt_any hnz 3))
    by_cases c1 : fieldM x 0 = lit 1
    · rw [ite_eq_left c1] at he hp
      rw [hp]; refine ⟨?_, ?_⟩
      · apply (check_rec _ _).mpr; rw [fieldM_node1_0]; peel_tag; trivial
      · rw [lineEndsM_rec, fieldM_node1_0, fieldM_node1_1]; peel_tag; rw [he, fstPair, sndPair]
    rw [ite_eq_right c1] at hx he hp
    by_cases c2 : fieldM x 0 = lit 2
    · rw [ite_eq_left c2] at hx he hp
      obtain ⟨a1, e1⟩ := ih1 hx
      rw [hp]; refine ⟨?_, ?_⟩
      · apply (check_rec _ _).mpr; rw [fieldM_node1_0, fieldM_node1_1]; peel_tag; exact a1
      · rw [lineEndsM_rec, fieldM_node1_0, fieldM_node1_1]; peel_tag
        rw [e1, he, fstPair, sndPair, fstPair, sndPair]
    rw [ite_eq_right c2] at hx he hp
    by_cases c3 : fieldM x 0 = lit 3
    · rw [ite_eq_left c3] at hx he hp
      obtain ⟨h1, h2, hmid⟩ := hx
      obtain ⟨a1, e1⟩ := ih1 h1; obtain ⟨a2, e2⟩ := ih2 h2
      rw [hp]; refine ⟨?_, ?_⟩
      · apply (check_rec _ _).mpr; rw [fieldM_node2_0, fieldM_node2_1, fieldM_node2_2]; peel_tag
        exact ⟨a1, a2, by rw [e1, e2, sndPair, fstPair, hmid]⟩
      · rw [lineEndsM_rec, fieldM_node2_0, fieldM_node2_1, fieldM_node2_2]; peel_tag
        rw [e1, e2, he, fstPair, sndPair, fstPair, sndPair]
    rw [ite_eq_right c3] at hx he hp
    by_cases c4 : fieldM x 0 = lit 4
    · rw [ite_eq_left c4] at hx he hp
      obtain ⟨a1, e1⟩ := ih1 hx
      rw [hp]; refine ⟨?_, ?_⟩
      · apply (check_rec _ _).mpr; rw [fieldM_node1_0, fieldM_node1_1]; peel_tag; exact a1
      · rw [lineEndsM_rec, fieldM_node1_0, fieldM_node1_1]; peel_tag
        rw [e1, he, fstPair, sndPair, fstPair, sndPair, paintEM_succ, paintEM_succ]
    rw [ite_eq_right c4] at hx he hp
    by_cases c5 : fieldM x 0 = lit 5
    · rw [ite_eq_left c5] at hx he hp
      obtain ⟨h1, h2⟩ := hx
      obtain ⟨a1, e1⟩ := ih1 h1; obtain ⟨a2, e2⟩ := ih2 h2
      rw [hp]; refine ⟨?_, ?_⟩
      · apply (check_rec _ _).mpr; rw [fieldM_node2_0, fieldM_node2_1, fieldM_node2_2]; peel_tag
        exact ⟨a1, a2⟩
      · rw [lineEndsM_rec, fieldM_node2_0, fieldM_node2_1, fieldM_node2_2]; peel_tag
        rw [e1, e2, he, fstPair, sndPair, fstPair, sndPair, fstPair, sndPair, paintEM_add, paintEM_add]
    rw [ite_eq_right c5] at hx he hp
    by_cases c6 : fieldM x 0 = lit 6
    · rw [ite_eq_left c6] at hx he hp
      obtain ⟨h1, h2⟩ := hx
      obtain ⟨a1, e1⟩ := ih1 h1; obtain ⟨a2, e2⟩ := ih2 h2
      rw [hp]; refine ⟨?_, ?_⟩
      · apply (check_rec _ _).mpr; rw [fieldM_node2_0, fieldM_node2_1, fieldM_node2_2]; peel_tag
        exact ⟨a1, a2⟩
      · rw [lineEndsM_rec, fieldM_node2_0, fieldM_node2_1, fieldM_node2_2]; peel_tag
        rw [e1, e2, he, fstPair, sndPair, fstPair, sndPair, fstPair, sndPair, paintEM_mul, paintEM_mul]
    rw [ite_eq_right c6] at hx he hp
    by_cases c7 : fieldM x 0 = lit 7
    · rw [ite_eq_left c7] at hx he hp
      obtain ⟨h3, he3⟩ := hx
      obtain ⟨a3, e3⟩ := ih3 h3
      rw [hp]; refine ⟨?_, ?_⟩
      · apply (check_rec _ _).mpr; rw [fieldM_node3_0, fieldM_node3_1, fieldM_node3_2, fieldM_node3_3]; peel_tag
        exact ⟨a3, by rw [e3, he3, fstPair, sndPair, paintEM_succ, paintEM_succ]⟩
      · rw [lineEndsM_rec, fieldM_node3_0, fieldM_node3_1, fieldM_node3_2]; peel_tag
        rw [he, fstPair, sndPair]
    rw [ite_eq_right c7] at hx he hp
    by_cases c8 : fieldM x 0 = lit 8
    · rw [ite_eq_left c8] at he hp
      rw [hp]; refine ⟨?_, ?_⟩
      · apply (check_rec _ _).mpr; rw [fieldM_node1_0]; peel_tag; trivial
      · rw [lineEndsM_rec, fieldM_node1_0, fieldM_node1_1]; peel_tag
        rw [he, fstPair, sndPair, paintEM_add, paintEM_zero]
    rw [ite_eq_right c8] at hx he hp
    by_cases c9 : fieldM x 0 = lit 9
    · rw [ite_eq_left c9] at he hp
      rw [hp]; refine ⟨?_, ?_⟩
      · apply (check_rec _ _).mpr; rw [fieldM_node2_0]; peel_tag; trivial
      · rw [lineEndsM_rec, fieldM_node2_0, fieldM_node2_1, fieldM_node2_2]; peel_tag
        rw [he, fstPair, sndPair, paintEM_add, paintEM_succ, paintEM_succ, paintEM_add]
    rw [ite_eq_right c9] at hx he hp
    by_cases c10 : fieldM x 0 = lit 10
    · rw [ite_eq_left c10] at he hp
      rw [hp]; refine ⟨?_, ?_⟩
      · apply (check_rec _ _).mpr; rw [fieldM_node1_0]; peel_tag; trivial
      · rw [lineEndsM_rec, fieldM_node1_0, fieldM_node1_1]; peel_tag
        rw [he, fstPair, sndPair, paintEM_mul, paintEM_zero]
    rw [ite_eq_right c10] at hx he hp
    by_cases c11 : fieldM x 0 = lit 11
    · rw [ite_eq_left c11] at he hp
      rw [hp]; refine ⟨?_, ?_⟩
      · apply (check_rec _ _).mpr; rw [fieldM_node2_0]; peel_tag; trivial
      · rw [lineEndsM_rec, fieldM_node2_0, fieldM_node2_1, fieldM_node2_2]; peel_tag
        rw [he, fstPair, sndPair, paintEM_mul, paintEM_succ, paintEM_add, paintEM_mul]
    rw [ite_eq_right c11] at hx; exact False.elim hx) d
  exact (hq d).mp hall hok

end StockSponsor.PRA.Anchored
#print axioms StockSponsor.PRA.Anchored.check_paint
