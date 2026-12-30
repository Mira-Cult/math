import StockSponsorPRAFromTree

/-! The actual arithmetic-line closure used by a shifted historical
Number tester. Orientation is a literal pair of endpoints in the
original signed bracket, not merely a homogeneous equality count. -/
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
namespace StockSponsor.PRA.Delayed.NumberLocal
open Aperture.PRA
variable {M : Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

local macro "step_tag" : tactic =>
  `(tactic| repeat first
    | rw [ite_eq_left (rfl : (lit _ : _) = lit _)]
    | rw [ite_eq_right (lit_ne (by decide))])

theorem line_add (d e x y u v C : M)
    (hd : lineCheckM d C = O) (he : lineCheckM e C = O)
    (ad : lineEndsM d = pairN x y) (ae : lineEndsM e = pairN u v) :
    lineCheckM (lnAddM d e) C = O ∧
      lineEndsM (lnAddM d e) = pairN (eAddM x u) (eAddM y v) := by
  constructor
  · rw [lineCheckM_rec,lnAddM,fieldM_node2_0,fieldM_node2_1,fieldM_node2_2]
    step_tag
    exact ite_one_iff.mpr ⟨hd,he⟩
  · rw [lineEndsM_rec,lnAddM,fieldM_node2_0,fieldM_node2_1,fieldM_node2_2]
    step_tag
    rw [ad,ae,fstPair,fstPair,sndPair,sndPair]

theorem line_mul (d e x y u v C : M)
    (hd : lineCheckM d C = O) (he : lineCheckM e C = O)
    (ad : lineEndsM d = pairN x y) (ae : lineEndsM e = pairN u v) :
    lineCheckM (lnMulM d e) C = O ∧
      lineEndsM (lnMulM d e) = pairN (eMulM x u) (eMulM y v) := by
  constructor
  · rw [lineCheckM_rec,lnMulM,fieldM_node2_0,fieldM_node2_1,fieldM_node2_2]
    step_tag
    exact ite_one_iff.mpr ⟨hd,he⟩
  · rw [lineEndsM_rec,lnMulM,fieldM_node2_0,fieldM_node2_1,fieldM_node2_2]
    step_tag
    rw [ad,ae,fstPair,fstPair,sndPair,sndPair]

def argOnce (row x : M) := cond (F row) (eAddM (G row) x) (eMulM (G row) x)
def lineOnce (row d : M) := cond (F row) (lnAddM (lnReflM (G row)) d) (lnMulM (lnReflM (G row)) d)

theorem line_once (row d x y C : M)
    (hd : lineCheckM d C = O) (he : lineEndsM d = pairN x y) :
    lineCheckM (lineOnce row d) C = O ∧
      lineEndsM (lineOnce row d) = pairN (argOnce row x) (argOnce row y) := by
  obtain ⟨checked,ends⟩ := lineCheck_refl (G row) C
  unfold lineOnce argOnce
  by_cases z : F row = Z
  · rw [z,condZ,condZ,condZ]
    exact line_add _ _ _ _ _ _ _ checked hd ends he
  · rw [condNZ z,condNZ z,condNZ z]
    exact line_mul _ _ _ _ _ _ _ checked hd ends he

#print axioms line_add
#print axioms line_mul
#print axioms line_once
end StockSponsor.PRA.Delayed.NumberLocal
