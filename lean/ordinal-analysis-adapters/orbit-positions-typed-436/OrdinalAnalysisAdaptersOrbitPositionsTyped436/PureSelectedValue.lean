import OrderSelectedPreservation
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.IterativeTermBuilders
import NativeSelectedSemantics
set_option autoImplicit false
set_option warningAsError true
namespace NativeLongAsk.IterativeCollapseTerms
open OrderFormation OrderGradedTyping NativeLazyReceipt

theorem pureRen {t : Term} (h : Pure t) (r : Nat→Nat) : Pure (t.ren r) := by
  induction h generalizing r with
  | var i => exact .var _
  | lam h ih=>exact .lam (ih _)
  | app hf ha ihf iha=>exact .app (ihf _) (iha _)
  | gen h ih=>exact .gen (ih _)
  | spec h ih=>exact .spec (ih _)

theorem pureTyRen {t : Term} (h : Pure t) (r : Nat→Nat) : Pure (t.tyRen r) := by
  induction h generalizing r with
  | var i=>exact .var _
  | lam h ih=>exact .lam (ih _)
  | app hf ha ihf iha=>exact .app (ihf _) (iha _)
  | gen h ih=>exact .gen (ih _)
  | spec h ih=>exact .spec (ih _)

theorem pureSub {t : Term} (h : Pure t) (s : Nat→Term) (hs : ∀ i,Pure (s i)) : Pure (t.sub s) := by
  induction h generalizing s with
  | var i=>exact hs i
  | lam h ih=>
    apply Pure.lam
    apply ih
    intro i; cases i with
    | zero=>exact .var _
    | succ i=>exact pureRen (hs i) _
  | app hf ha ihf iha=>exact .app (ihf _ hs) (iha _ hs)
  | gen h ih=>apply Pure.gen; exact ih _ (fun i=>pureTyRen (hs i) _)
  | spec h ih=>exact .spec (ih _ hs)

theorem pureTySub {t : Term} (h : Pure t) (s : Nat→Ty) : Pure (t.tySub s) := by
  induction h generalizing s with
  | var i=>exact .var _
  | lam h ih=>exact .lam (ih _)
  | app hf ha ihf iha=>exact .app (ihf _) (iha _)
  | gen h ih=>exact .gen (ih _)
  | spec h ih=>exact .spec (ih _)

theorem pureSelected {t u : Term} {o : Option Nat} (e : Selected t o u) (h : Pure t) : Pure u := by
  induction e with
  | beta hv=>
    cases h with
    | app hf hx=>
      cases hf with
      | lam hb=>
        apply pureSub hb
        intro i; cases i with | zero=>exact hx | succ i=>exact .var _
  | typeBeta k b a=>
    cases h with
    | spec hf=>
      cases hf with
      | gen hb=>exact pureTySub hb _
  | reply=>cases h
  | appL e ih=>cases h with | app hf ha=>exact .app (ih hf) ha
  | appR hv e ih=>cases h with | app hf ha=>exact .app hf (ih ha)
  | spec e ih=>cases h with | spec hf=>exact .spec (ih hf)
  | ask=>cases h

theorem pureSilent {t u : Term} (e : Silent t u) (h : Pure t) : Pure u := by
  induction e with
  | refl=>exact h
  | step e _ ih=>exact ih (pureSelected e h)

theorem gradedSilentClosed {t u : Term} {g : Nat} {A : Ty} (e : Silent t u) (h : GTyped g [] [] t A) :
    GTyped g [] [] u A := by
  induction e with
  | refl=>exact h
  | step e _ ih=>
    apply ih
    exact GTyped.selected e h (by intro i k hk; simp at hk) (by intro i a ha; simp at ha)

def Tm.silentClosed {g : Nat} {A : Ty} (t : Tm g [] [] A) {u : Term} (e : Silent t.term u) : Tm g [] [] A :=
  ⟨u,gradedSilentClosed e t.typed,pureSilent e t.pure⟩

#print axioms pureSilent
#print axioms gradedSilentClosed
end NativeLongAsk.IterativeCollapseTerms
