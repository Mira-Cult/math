import NativeStreamTrace
import NativeSelectionLaws

namespace NativeQuery.NativeTerminalTrace
open NativeLongAsk NativeLazyReceipt NativeStreamTrace

/-- A selected step for a fixed observation is deterministic. -/
theorem selectedDet {t u v : Term} {o : Option Nat}
    (h : Selected t o u) (k : Selected t o v) : u=v := by
  have noVal {t o u} (h : Selected t o u) : ¬Value t := by
    intro v
    cases v <;> cases h
  induction h generalizing v with
  | beta vx =>
    cases k with
    | beta => rfl
    | appL h=>exact False.elim (noVal h (.lam _ _))
    | appR _ h=>exact False.elim (noVal h vx)
  | typeBeta kind body arg =>
    cases k with
    | typeBeta=>rfl
    | spec hs=>exact False.elim (noVal hs (.gen _ _))
  | reply n vf =>
    cases k with
    | reply=>rfl
    | ask h=>exact False.elim (noVal h vf)
  | appL h ih =>
    cases k with
    | beta=>exact False.elim (noVal h (.lam _ _))
    | appL k=>rw [ih k]
    | appR vf _=>exact False.elim (noVal h vf)
  | appR vf h ih =>
    cases k with
    | beta va=>exact False.elim (noVal h va)
    | appL h' =>exact False.elim (noVal h' vf)
    | appR _ h'=>rw [ih h']
  | spec h ih =>
    cases k with
    | typeBeta=>exact False.elim (noVal h (.gen _ _))
    | spec k=>rw [ih k]
  | ask h ih =>
    cases k with
    | reply _ vf=>exact False.elim (noVal h vf)
    | ask k=>rw [ih k]

theorem silentReplyExclusive {t u v : Term} {n : Nat}
    (h : Selected t none u) (k : Selected t (some n) v) : False := by
  have e := (mode_selected h).symm.trans (mode_selected k)
  simp [labelMode] at e

/-- Any actual chronological run from the same program and stream can
consume no more replies than a finite terminal execution. -/
theorem terminalIndexBound {r : Nat→Nat} {i j : Nat} {t u : Term}
    (h : Trace r i t j u) (hu : ∀ o z, ¬Selected u o z) :
    ∀ k v, Trace r i t k v → k≤j := by
  induction h with
  | refl i t =>
    intro k v he
    cases he with
    | refl => omega
    | silent h _ => exact False.elim (hu _ _ h)
    | ask h _ => exact False.elim (hu _ _ h)
  | silent h ht ih =>
    intro k v he
    cases he with
    | refl => exact indexMono ht
    | silent h' he =>
      cases selectedDet h h'
      exact ih hu _ _ he
    | ask h' _ => exact False.elim (silentReplyExclusive h h')
  | ask h ht ih =>
    intro k v he
    cases he with
    | refl => have e := indexMono ht; omega
    | silent h' _ => exact False.elim (silentReplyExclusive h' h)
    | ask h' he =>
      cases selectedDet h h'
      exact ih hu _ _ he

theorem valueNoStep {t o u : _} (h : Value t) : ¬Selected t o u := by
  intro e; cases h <;> cases e

theorem silentValueUnique {t u v : Term} (h : Silent t u) (k : Silent t v)
    (hu : Value u) (hv : Value v) : u=v := by
  induction h generalizing v with
  | refl =>
    cases k with
    | refl => rfl
    | step e _ => exact False.elim (valueNoStep hu e)
  | step e _ ih =>
    cases k with
    | refl => exact False.elim (valueNoStep hv e)
    | step e' k =>
      cases selectedDet e e'
      exact ih k hu hv

#print axioms silentValueUnique
#print axioms terminalIndexBound
end NativeQuery.NativeTerminalTrace
