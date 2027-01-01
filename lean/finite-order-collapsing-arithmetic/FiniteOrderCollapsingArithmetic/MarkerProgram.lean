-- Search terms · guarded marker code | validity check | raw embedding
import FiniteOrderCollapsingArithmetic.ClockNativeLegalityParity

/-!
The literal marker program computes the canonical host embedding on every
accepted word. In fact the syntactic agreement holds before the acceptance
guard. This identifies the program's own support and incidence data, not
only the decoded clock seat.
-/
set_option autoImplicit false

namespace FiniteTrace.ClockNative.Parity
open Aperture.Bridge Aperture.Code Aperture.PRA
open Aperture.PRA.Rows Aperture.PRA.Exec Coding Raw StagedBH

theorem range_pack (n : Nat) : at1 rangeCode n = packN (List.range n) := by
  apply wordExt
  · rw [range_width, pack_width, List.length_range]
  · intro i hi
    rw [range_width] at hi
    rw [range_slot hi, pack_slot _ _ (by simpa using (lt_nat _ _).mp hi), List.getElem_range]

theorem decorate_pack (w : List Nat) :
    at1 decorate (packN w) = packN ((lists w).map packN) := by
  unfold lists
  apply wordExt
  · simp only [decorate_width, pack_width, List.length_map]
  · intro i hi
    rw [decorate_width] at hi
    have h : i < w.length := by rwa [pack_width, lt_nat] at hi
    rw [decorate_slot hi, pack_slot _ _ h, range_pack,
        pack_slot _ _ (by simpa using h), List.getElem_map, List.getElem_map]

theorem max_pack (w : List Nat) : at1 maxCode (packN w) = maxDigit w := by
  rw [max_at, pack_width]
  apply Nat.le_antisymm
  · by_cases hz : at2 maxScan w.length (packN w) = 0
    · exact hz ▸ Nat.zero_le _
    obtain ⟨hi,he⟩ := argmax_correct _ _ hz
    have h := (lt_nat _ _).mp hi
    rw [pack_slot _ _ h] at he
    exact he ▸ digit_le w _ (List.getElem_mem h)
  · apply Nat.le_of_not_gt
    intro h
    obtain ⟨a,ha,lt⟩ := belowMax_covered w _ h
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp ha
    have ge := max_all w.length (packN w) i ((lt_nat _ _).mpr hi)
    rw [pack_slot _ _ hi] at ge
    exact notLT _ (leTrans ((lt_nat _ _).mpr lt) ge)

theorem support_pack (n : Nat) :
    at1 constantSupport n =
      packN ((omegaSupports (Trace := Trace) 0 (List.range n)).map encode) := by
  unfold omegaSupports
  apply wordExt
  · simp only [support_width, pack_width, List.length_map, List.length_range]
  · intro i hi
    rw [support_width] at hi
    rw [support_slot hi, pack_slot _ _ (by simpa using (lt_nat _ _).mp hi),
        List.getElem_map, List.getElem_map, List.getElem_range, encode]

theorem marker_pack (g d : Nat) (w : List Nat) :
    at1 markerCode (seat g d (packN w)) = encode (mark g d w) := by
  rw [marker_at, decorate_pack, max_pack, support_pack, mark, encode]
  rfl

/-- Unary PR program for a fixed grade and width, on the original KB packing. -/
def place (g d : Nat) : PR 1 :=
  pair (constant g) (inc (pair (constant d) (.proj 0)))

def markerProgram (g d : Nat) : PR 1 := one markerCode (place g d)

/-- Zero on rejected inputs and successor of the actual marker otherwise. -/
def checkedMarkerProgram (g d : Nat) : PR 1 :=
  chooseZero (one Aperture.Graded.Wide.literalValid (place g d))
    .zero (inc (markerProgram g d))

theorem place_eval (g d n : Nat) : unary (place g d) n = seat g d n := by
  unfold unary place seat consN
  rw [runPair, runConstant, runInc, runPair, runConstant, pair_nat, pair_nat]
  rfl

theorem markerProgram_eval (g d : Nat) (w : List Nat) :
    unary (markerProgram g d) (packN w) = encode (mark g d w) := by
  unfold unary markerProgram
  rw [runOne]
  change at1 markerCode (unary (place g d) (packN w)) = _
  rw [place_eval, marker_pack]

theorem checkedMarkerProgram_eval (g d : Nat) (w : List Nat) :
    unary (checkedMarkerProgram g d) (packN w) =
      if accepted g d w then encode (mark g d w) + 1 else 0 := by
  unfold unary checkedMarkerProgram
  rw [runChoose, runOne, runInc]
  change (if at1 Aperture.Graded.Wide.literalValid (unary (place g d) (packN w)) = 0
    then 0 else unary (markerProgram g d) (packN w) + 1) = _
  rw [place_eval, markerProgram_eval]
  by_cases h : accepted g d w = true
  · rw [ite_eq_right ((literalAccepted _ _ _).mpr h), ite_eq_left h]
  · rw [ite_eq_left (Decidable.byContradiction (fun e => h ((literalAccepted _ _ _).mp e))), ite_eq_right h]

end FiniteTrace.ClockNative.Parity
