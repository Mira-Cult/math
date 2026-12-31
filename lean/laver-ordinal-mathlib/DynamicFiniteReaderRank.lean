import DynamicFiniteReaderCore
namespace NativeQuery.DynamicFiniteReader
open NativeLongAsk NativeLazyReceipt Aperture.Bridge NativeLongAsk.FinitePlan.Numeric NativeQuery.NativeSelectedSemantics NativeLongAsk.HistoricalQuietGraph NativeConcreteOrdinal NativeLazyReceipt.Semantic NativeQuery.NativeSourceReceiptExact Ordinal
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] sourceOrdinalRank readerState
theorem childCountRank (q : State) (f : Nat→Nat) (a : active q=true)
    (e : ∀ r,(queryAt q r).val=quietBody (f r)) :
    sourceOrdinalRank source q=⨆ n : Nat,(f n:Ordinal.{0})+1 := by
  rw [(sourceOrdinalSpec source).2 q a]
  have es : NativeOrdinalActualSchedule.scheduled source (sourceOrdinalRank source) q =
      fun i=>(f (diagPair i).1:Ordinal.{0}) := by
    funext i
    unfold NativeOrdinalActualSchedule.scheduled
    exact quietBodyRank (queryAt q (diagPair i).1) (f (diagPair i).1) (e _)
  rw [es]
  change (⨆ i : Nat,(f (diagPair i).1:Ordinal.{0})+1)=_
  apply le_antisymm
  · apply Ordinal.iSup_le
    intro i
    exact Ordinal.le_iSup (fun n : Nat=>(f n:Ordinal.{0})+1) (diagPair i).1
  · apply Ordinal.iSup_le
    intro n
    obtain ⟨i,hi⟩:=diagPair_surj n 0
    have he:=Ordinal.le_iSup (fun i : Nat=>(f (diagPair i).1:Ordinal.{0})+1) i
    rw [hi] at he
    exact he
theorem readerActive (p : PR 2) (c : Nat) : active (readerState p c)=true := by
  obtain ⟨u,hu,_⟩:=readerReply p c 0
  apply (activeIff _ 0).mpr
  exact ⟨u,by rw [readerState_val]; exact hu⟩
theorem readerChild (p : PR 2) (c r : Nat) : (queryAt (readerState p c) r).val=quietBody (test p c r) := by
  obtain ⟨u,hu,hv⟩:=readerReply p c r
  rw [←readerState_val p c] at hu
  exact macroUnique (queryAtMacro _ r (readerActive p c)) ⟨u,hu,hv⟩ (queryAt _ r).property.2
    (by rintro ⟨v,h⟩;exact repeatQuiet _ v h)
theorem readerOrdinalRank (p : PR 2) (c : Nat) :
    sourceOrdinalRank source (readerState p c)=⨆ n : Nat,(test p c n:Ordinal.{0})+1 :=
  childCountRank (readerState p c) (test p c) (readerActive p c) (readerChild p c)
#print axioms readerChild
#print axioms readerOrdinalRank
end NativeQuery.DynamicFiniteReader
