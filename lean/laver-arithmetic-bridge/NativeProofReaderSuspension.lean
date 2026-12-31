import NativeProofReaderRuntime
import NativeTraceSuspension
import GradedClocks.HistoryTrace
import FiniteOrderAnalysis.TaggedPresentations
set_option autoImplicit false
namespace NativeQuery.NativeProofReaderRuntime
open NativeLongAsk NativeStreamTrace NativeChronologicalOracle
open Aperture.Tier.Source.Target (Input)
open Aperture.Bridge Aperture.KB

theorem repliesLength (r : Nat→Nat) (i n : Nat) : (replies r i n).length=n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp [replies,ih]

theorem repliesLookup (r : Nat→Nat) (i n j : Nat) (h : j<n) :
    (replies r i n)[j]?=some (r (i+j)) := by
  induction n generalizing i j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero => simp [replies]
    | succ j => simpa [replies,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using ih (i+1) j (by omega)

theorem repliesOfList (xs : List Nat) :
    replies (fun i=>(xs[i]?).getD 0) 0 xs.length = xs := by
  apply List.ext_getElem?
  intro j
  by_cases hj : j<xs.length
  · rw [repliesLookup _ _ _ _ hj]
    cases h : xs[j]? with
    | none => exact False.elim ((Nat.not_lt_of_ge ((List.getElem?_eq_none_iff).mp h)) hj)
    | some a => simp [h]
  · rw [List.getElem?_eq_none (by rw [repliesLength]; omega),List.getElem?_eq_none (by omega)]

/-- A consecutive descending list in the actual accepted comparator
reaches the next native question, with its complete chronological
label transcript. This follows from the original accepted proof's
literal first-failure theorem; no abstract rank/reader substitution. -/
theorem descendingListSuspends {n : Nat} (i : Input n) (xs : List Nat)
    (hdesc : ∀ j, j+1<xs.length →
      test i.code ((xs[j+1]?).getD 0) ((xs[j]?).getD 0)=1) :
    ∃ v w, LabeledTrace (proofReader i).term xs v ∧
      Selected v (some 0) w := by
  let r : Nat→Nat := fun j=>(xs[j]?).getD 0
  obtain ⟨j,u,hu,hj,hpre,hfail,hn⟩ := proofReaderTerminal i r
  have hlen : xs.length<j := by
    apply Classical.byContradiction
    intro h
    have h' := hdesc (j-2) (by omega)
    have e : j-2+1=j-1 := by omega
    exact hfail (by simpa [r,e] using h')
  obtain ⟨v,w,hv,hw⟩ := hu.atAsk (k:=xs.length) (Nat.zero_le _) hlen
  have hlabels := exactReplies hv
  rw [Nat.sub_zero,show replies r 0 xs.length=xs from repliesOfList xs] at hlabels
  have hz : r xs.length=0 := by simp [r]
  exact ⟨v,w,hlabels,hz ▸ hw⟩

/-- The fixed native history comparator must be the literal comparator
of the original accepted proof. The conclusion then applies to every
legal history including the empty history. -/
theorem clockPrefixSuspends {n : Nat} (i : Input n) (t : Aperture.Tree Nat)
    (codeExact : ∀ a b, test i.code a b = if earlier t a b then 1 else 0)
    (w : Word) (hw : valid t w=true) :
    ∃ v u, LabeledTrace (proofReader i).term (prefixTrace w) v ∧
      Selected v (some 0) u := by
  apply descendingListSuspends i
  intro j hj
  rw [codeExact,(prefixTraceDesc t w hw).adjacent hj]
  rfl

/-- Uses the existing accepted finite-width proof family, not a
new proof search or a new comparator. -/
theorem fixedClockPrefixSuspends (g d : Nat) (w : Word)
    (hw : valid (Aperture.Graded.cap g d true) w=true) :
    ∃ v u, LabeledTrace
      (proofReader (FiniteOrderAnalysis.TaggedPresentations.fixedPresent g d (g+2) (Nat.le_refl _)).toInput).term
      (prefixTrace w) v ∧ Selected v (some 0) u := by
  apply clockPrefixSuspends
  · intro a b
    change test (Aperture.Graded.Code.program g d) a b =
      if earlier (Aperture.Graded.cap g d true) a b then 1 else 0
    exact Aperture.Graded.Code.decides g d a b
  · exact hw

#print axioms fixedClockPrefixSuspends
#print axioms descendingListSuspends
#print axioms clockPrefixSuspends
end NativeQuery.NativeProofReaderRuntime