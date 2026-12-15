import TMLibPA.BetaWholeInverse

namespace TMLibPA.BetaNewNumerator
open BeeperPA.Spec.PA BeeperPA.PAControls TMLibPA.CertifiedArithmetic
open TMLibPA.QuantifierBounds TMLibPA.RelationalLet
open TMLibPA.BetaWrite TMLibPA.BetaAppend TMLibPA.BetaWholeInverse
set_option autoImplicit false

def savedRows (newB : Term) : Form :=
  .bAll 11 (.var 4) (.all 9 (.imp
    (boundedSlot 21 (.var 2) indexMod (.var 9))
    (boundedSlot 21 newB indexMod (.var 9))))
def newNumeratorBody (newB : Term) : Form :=
  .and (savedRows newB) (boundedSlot 21 newB nextMod (.var 18))
def freshBank : Form := .ex 8 (newNumeratorBody (.var 8))

theorem publish_new_numerator : Derives (.imp emitted freshBank) := by
  let B' := Term.add (.var 2) delta
  let P := newNumeratorBody (.var 8)
  have safe : SafeSubst 8 B' P := (safeCheck_exact _ _ _).mp (by decide)
  have H := ex_enter 8 B' P safe
  have hf : 19 ∉ freshBank.freeVars := by decide
  exact from_exists 19 hf H

/-- No separate inverse or common-prefix-multiple receipt is a
hypothesis. The one pre-existing coefficient must already be good for
this endpoint; same old numerator retained until true successor slot. -/
theorem append_with_good_coefficient :
    Derives (.imp (.and covered targetRange) freshBank) := by
  let T := triple n U V H
  have begin : Derives (.imp (.and T targetRange) freshBank) :=
    imp_syl authorized_append publish_new_numerator
  have open0 : Derives (.imp T (.imp targetRange freshBank)) :=
    discharge_and begin
  have unwrapped : Derives (.imp (offers n) (.imp targetRange freshBank)) :=
    from_exists 14 (by decide) (from_exists 16 (by decide) (from_exists 17 (by decide) open0))
  let G := Form.and covered targetRange
  have h1 : Derives (.imp G (.imp targetRange freshBank)) :=
    imp_syl (imp_syl (and_left _ _) common_inverse_exists) unwrapped
  exact imp_mp_ctx h1 (and_right _ _)

#print axioms append_with_good_coefficient
end TMLibPA.BetaNewNumerator
