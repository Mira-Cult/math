import MarkerShift
import ReceiptTree
import ReceiptBranch
import NativeRawForwardBridge
import FiniteOrderAnalysis.Internal.ApertureBasalEnvelope

/-! Numerical history order and strict rank bound for the actual native
finite-kind reader grammar. All root types, not just compiler outputs,
are admitted. Receipt completeness from the term-level evaluator is a
different theorem, so this module states the rank of the actual
least-receipt history tree. -/
namespace NativeQuery.ReaderRankUpper
open Z3Source
open Aperture Aperture.Bridge Aperture.Formula Aperture.MarkerAddress
open Aperture.Levels Aperture.Tree Aperture.Descent
open NativeLongAsk.FinitePlan.Numeric
open NativeQuery.MarkerShift
noncomputable section

def receiptProgram (q : Nat) : PR 2 :=
  shiftOrder (beforeCodePR HistoricalCodec.markerNative q)

theorem receiptExact (q y x : Nat) :
    test (receiptProgram q) y x =
      if beforeCode HistoricalCodec.markerNative q (y+2) (x+2) then 1 else 0 := by
  rw [receiptProgram,shiftExact,beforeCodeExact]

theorem receiptOne (q y x : Nat) :
    test (receiptProgram q) y x = 1 ↔
      beforeCode HistoricalCodec.markerNative q (y+2) (x+2) = true := by
  rw [receiptExact]
  cases beforeCode HistoricalCodec.markerNative q (y+2) (x+2) <;> decide

/-- All raw typed roots, with the same grade as their actual
finite-kind typing and any fixed accepted finite initial trace. -/
theorem receiptStock {k : Nat} (hk : 2 ≤ k) (t : NativeLongAsk.Term)
    (a : NativeLongAsk.Ty) (ht : RawTypedFwd k (fun _ => 0) [] t a)
    (hs : tmScoped 0 0 t) (quiet : NativeLongAsk.Term)
    (trace : LiteralSourceTrace (HistoricalCodec.tCode t) (HistoricalCodec.tCode quiet)) :
    ∃ p : Pf, infer (Ctx.empty k) p =
      some ⟨[],[WO (formula (receiptProgram (HistoricalCodec.tCode quiet)))]⟩ :=
  shiftStock hk _ (rawHistoricalRootStock hk t a ht hs quiet trace)

def receiptPresent (k q : Nat) (p : Pf)
    (hp : infer (Ctx.empty k) p = some ⟨[],[WO (formula (receiptProgram q))]⟩) :
    Present k where
  code := receiptProgram q
  proof := p
  checked := hp
  binary y x := by rw [receiptExact]; split <;> simp
  irreflexive x := by rw [receiptExact,beforeCode_irrefl]; decide
  transitive := by
    intro x y z hxy hyz
    apply (receiptOne q _ _).mpr
    exact beforeCode_trans _ _ _ _ _ ((receiptOne q _ _).mp hxy) ((receiptOne q _ _).mp hyz)
  linear x y := by
    rcases beforeCode_linear HistoricalCodec.markerNative q (x+2) (y+2) with e|e|e
    · exact .inl (by omega)
    · exact .inr (.inl ((receiptOne q _ _).mpr e))
    · exact .inr (.inr ((receiptOne q _ _).mpr e))

/-- Exact PR comparison of actual chronological receipt addresses,
with invalid addresses padded numerically. The two extra numerical
seed codes of the legacy comparator have been removed. -/
theorem certifiedPresentation {k : Nat} (hk : 2 ≤ k) (t : NativeLongAsk.Term)
    (a : NativeLongAsk.Ty) (ht : RawTypedFwd k (fun _ => 0) [] t a)
    (hs : tmScoped 0 0 t) (quiet : NativeLongAsk.Term)
    (trace : LiteralSourceTrace (HistoricalCodec.tCode t) (HistoricalCodec.tCode quiet)) :
    ∃ i : Present k, i.code = receiptProgram (HistoricalCodec.tCode quiet) := by
  obtain ⟨p,hp⟩ := receiptStock hk t a ht hs quiet trace
  exact ⟨receiptPresent k _ p hp,rfl⟩

/-- Every admitted macro history has the same exact receipt address
after removing the two seed numbers. -/
theorem receiptEdge (q t : Nat) (w : Path) (r : Receipt)
    (h : check HistoricalCodec.markerNative q w = some t)
    (hr : accepts HistoricalCodec.markerNative t r = true) :
    test (receiptProgram q) (rawWord (w ++ [r])) (rawWord w) = 1 := by
  rw [receiptProgram,shiftExact]
  change test (beforeCodePR HistoricalCodec.markerNative q)
    (encodePath (w ++ [r])) (encodePath w) = 1
  exact literalNumericStep _ _ _ _ _ h hr

/-- Child relation on the actual numerical indices, with the receipt
checker on the present path. Missing parse/receipt is not an edge. -/
abbrev ReceiptChild (q w v : Nat) : Prop :=
  NativeQuery.ReceiptBranch.Child HistoricalCodec.markerNative q w v

theorem childInOrder (q w v : Nat) (h : ReceiptChild q w v) :
    test (receiptProgram q) v w = 1 :=
  (receiptOne q v w).mpr (NativeQuery.ReceiptBranch.childDecreases _ _ _ _ h)

def readerTree {k : Nat} (i : Present k) (q : Nat)
    (e : i.code = receiptProgram q) : Tree Nat :=
  historyTree (order i) (ReceiptChild q)
    (fun w v h => by change test i.code v w = 1; rw [e]; exact childInOrder q w v h) 0

/-- Strict bound in the calibrated grade, for the marker history tree
of every closed raw typed root, after any accepted initial trace.
No source-proof or proof-search premise on the raw program is used. -/
theorem readerStrict {k : Nat} (hk : 2 ≤ k) (t : NativeLongAsk.Term)
    (a : NativeLongAsk.Ty) (ht : RawTypedFwd k (fun _ => 0) [] t a)
    (hs : tmScoped 0 0 t) (quiet : NativeLongAsk.Term)
    (trace : LiteralSourceTrace (HistoricalCodec.tCode t) (HistoricalCodec.tCode quiet))
    (full : Bool) :
    ∃ i : Present k, ∃ e : i.code = receiptProgram (HistoricalCodec.tCode quiet),
      Earlier (readerTree i _ e) (level k full) := by
  obtain ⟨i,e⟩ := certifiedPresentation hk t a ht hs quiet trace
  refine ⟨i,e,fun h => Levels.Zero.proper hk i full ?_⟩
  exact Tree.trans h (historyTreeBelow _ _ _ _)

end
#print axioms receiptStock
#print axioms certifiedPresentation
#print axioms readerStrict
end NativeQuery.ReaderRankUpper
