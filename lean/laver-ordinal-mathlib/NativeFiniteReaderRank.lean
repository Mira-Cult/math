import NativeFiniteReader
import NativeHistoricalTypedUpper
import NativeSourceReceiptExact
namespace NativeQuery.NativeFiniteReader
open NativeLongAsk NativeLazyReceipt NativeLongAsk.HistoricalQuietGraph
open NativeQuery.NativeSourceReceiptExact NativeConcreteOrdinal Aperture.Bridge
open Ordinal NativeLazyReceipt.Semantic
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
noncomputable section
def finiteRoot (g n : Nat) : State :=
  ⟨raw n, typedAcc (by omega : 2≤g+2) (raw n) CN (rawTyped g n).1 (rawTyped g n).2,
    fun ⟨u,h⟩ => rawQuiet n u h⟩
theorem finiteRoot_val (g n : Nat) : (finiteRoot g n).val = raw n := rfl
attribute [irreducible] finiteRoot
theorem finiteRootGrade (g n : Nat) : GradeRoot (g+2) (finiteRoot g n) :=
  ⟨raw n,CN,(rawTyped g n).1,(rawTyped g n).2,by rw [stateCode,finiteRoot_val]; exact .nil _⟩
theorem constantNextRank (q p : State) (a : active q=true)
    (e : ∀ i, source.next q i=p) :
    sourceOrdinalRank source q = sourceOrdinalRank source p+1 := by
  rw [(sourceOrdinalSpec source).2 q a]
  have es : NativeOrdinalActualSchedule.scheduled source (sourceOrdinalRank source) q =
      fun _ : Nat => sourceOrdinalRank source p := by
    funext i
    unfold NativeOrdinalActualSchedule.scheduled
    rw [e]
  rw [es]
  change (⨆ _ : Nat, sourceOrdinalRank source p+1)=sourceOrdinalRank source p+1
  exact le_antisymm (Ordinal.iSup_le (fun _=>le_rfl)) (Ordinal.le_iSup (fun _ : Nat => sourceOrdinalRank source p+1) 0)

theorem finiteRootRank (g n : Nat) : sourceOrdinalRank source (finiteRoot g n) = (n : Ordinal) := by
  induction n with
  | zero =>
    have h : active (finiteRoot g 0)=false := by
      cases a : active (finiteRoot g 0)
      · rfl
      · obtain ⟨u,hu⟩ := (activeIff _ 0).1 a
        rw [finiteRoot_val] at hu
        exact False.elim (NativeQuery.NativeTerminalTrace.valueNoStep (Value.gen _ _ : Value (raw 0)) hu)
    rw [(sourceOrdinalSpec source).1 _ h]
    rfl
  | succ n ih =>
    obtain ⟨v,hv,hs⟩ := rawMacro n 0
    have a := (activeIff (finiteRoot g (n+1)) 0).2 ⟨v,by rw [finiteRoot_val]; exact hv⟩
    have e (m : Nat) : queryAt (finiteRoot g (n+1)) m=finiteRoot g n := by
      obtain ⟨v,hv,hs⟩ := rawMacro n m
      exact queryAtUnique _ _ m a ⟨v,by rw [finiteRoot_val]; exact hv,by rw [finiteRoot_val]; exact hs⟩
    have en (i : Nat) : source.next (finiteRoot g (n+1)) i = finiteRoot g n :=
      by simpa only [source] using e (diagPair i).1
    rw [constantNextRank _ _ a en,ih,Nat.cast_succ]
#print axioms finiteRootGrade
#print axioms finiteRootRank
end
end NativeQuery.NativeFiniteReader
