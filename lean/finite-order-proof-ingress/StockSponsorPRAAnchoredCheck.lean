import StockSponsorPRAAnchorBridge

/-!
**Search terms** · pending line inversion | anchored check recursion | arithmetic transition

Expose precisely the checks consumed by each pending line instruction.
A returned value still uses the ordinary ambient line predicate.
-/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.PRA.Anchored
open Aperture.PRA
attribute [local instance] Classical.propDecidable

theorem check_rec {M : Type} [Ops M] [Model M] (d F : M) :
    let t := fieldM d 0
    let x := fieldM d 1
    let y := fieldM d 2
    let z := fieldM d 3
    at2 checkPR d F = O ↔
      if t = lit 0 then HypOK d F
      else if t = lit 1 then True
      else if t = lit 2 then at2 checkPR x F = O
      else if t = lit 3 then
        at2 checkPR x F = O ∧ at2 checkPR y F = O ∧
          G (lineEndsM x) = Aperture.PRA.F (lineEndsM y)
      else if t = lit 4 then at2 checkPR x F = O
      else if t = lit 5 then at2 checkPR x F = O ∧ at2 checkPR y F = O
      else if t = lit 6 then at2 checkPR x F = O ∧ at2 checkPR y F = O
      else if t = lit 7 then
        at2 checkPR z F = O ∧ lineEndsM z = pairN (eSuccM x) (eSuccM y)
      else if t = lit 8 then True
      else if t = lit 9 then True
      else if t = lit 10 then True
      else if t = lit 11 then True else False := by
  intro t x y z
  by_cases h : t = lit 0
  · rw [ite_eq_left h, check_tag0 d F h]
  rw [check_split, lineCheckM_rec, marked_rec]
  dsimp only [t, x, y, z] at h ⊢
  simp only [ite_eq_right h, check_split]
  by_cases t1 : fieldM d 0 = lit 1
  · simp [t1]
  simp only [ite_eq_right t1]
  by_cases t2 : fieldM d 0 = lit 2
  · simp [t2]
  simp only [ite_eq_right t2]
  by_cases t3 : fieldM d 0 = lit 3
  · simp only [ite_eq_left t3, ite_one_iff]; grind
  simp only [ite_eq_right t3]
  by_cases t4 : fieldM d 0 = lit 4
  · simp [t4]
  simp only [ite_eq_right t4]
  by_cases t5 : fieldM d 0 = lit 5
  · simp only [ite_eq_left t5, ite_one_iff]; grind
  simp only [ite_eq_right t5]
  by_cases t6 : fieldM d 0 = lit 6
  · simp only [ite_eq_left t6, ite_one_iff]; grind
  simp only [ite_eq_right t6]
  by_cases t7 : fieldM d 0 = lit 7
  · simp only [ite_eq_left t7, ite_one_iff]; grind
  simp only [ite_eq_right t7]
  by_cases t8 : fieldM d 0 = lit 8
  · simp [t8]
  simp only [ite_eq_right t8]
  by_cases t9 : fieldM d 0 = lit 9
  · simp [t9]
  simp only [ite_eq_right t9]
  by_cases t10 : fieldM d 0 = lit 10
  · simp [t10]
  simp only [ite_eq_right t10]
  by_cases t11 : fieldM d 0 = lit 11
  · simp [t11]
  simp only [ite_eq_right t11]
  simp [zeroNeOne]

end StockSponsor.PRA.Anchored
#print axioms StockSponsor.PRA.Anchored.check_rec
