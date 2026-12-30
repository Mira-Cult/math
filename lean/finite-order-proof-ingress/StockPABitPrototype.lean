import StockPAIdentityShift
import StockPAZeroShift
import StockPAProfileQuote

/-! Scalar finite-code profile of a fixed PA template. This is proof
metadata; no client evaluates a source-specific material producer to
choose its quote. -/
namespace StockPABitPrototype
open Z3Source RichGentzen RichGentzen.Signed StockPAOuterShift
open StockQuoteSyntaxSizes (units)
open StockReceiptFieldBound (highest)
open StockLiteralBitBound (treeExpr materialBits)

def peak : Tree → Nat
  | .allT s _ _ p | .betaT s _ _ p | .betaF s _ _ p => max s (peak p)
  | .fresh s _ j p => max s (max j (peak p))
  | .notT _ p | .notF _ p | .andT _ _ p => peak p
  | .andF _ _ p q => max (peak p) (peak q)
  | _ => 0

theorem peakShift (n : Nat) (t : Tree) : peak (tree n t) ≤ n+peak t := by
  induction t <;> simp only [peak,tree] at * <;> omega

def profile (a : PAAxiom) : Nat × Nat :=
  let t := StockPALeavesSymbolicSix.kit [] a
  let xs := treeExpr t
  ((xs.map units).foldl max 0, max (peak t) ((xs.map highest).foldl max 0))

def upper (q : Nat × Nat) (u b : Nat) : Nat :=
  let w := 1+b+q.2
  (4+2*w+2*((4+2*w)*q.1))*u

theorem foldMaxBase (l : List Nat) (z : Nat) : z ≤ l.foldl max z := by
  induction l generalizing z with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    exact Nat.le_trans (Nat.le_max_left z x) (ih (max z x))

theorem foldMax {r : Nat} {l : List Nat} (z : Nat) (h : r ∈ l) :
    r ≤ l.foldl max z := by
  induction l generalizing z with
  | nil => cases h
  | cons x xs ih =>
    cases h with
    | head => exact Nat.le_trans (Nat.le_max_right z r) (foldMaxBase xs (max z r))
    | tail _ rest => exact ih _ rest

theorem shapeBound (a : PAAxiom) (C : Br) (exactShape :
    StockPALeavesSymbolicSix.kit C a =
      tree (bound C) (StockPALeavesSymbolicSix.kit [] a)) :
    let p := StockPALeavesSymbolicSix.kit C a
    let b := bound C
    let w := 1+b+(profile a).2
    (∀ e ∈ treeExpr p, units e ≤ (profile a).1 ∧ highest e < w) ∧
    peak p < w ∧ materialBits w p ≤ upper (profile a) (StockPAProfileQuote.quote a) b := by
  let t := StockPALeavesSymbolicSix.kit [] a
  let R := StockPALeavesSymbolicSix.kit C a
  have cap : ∀ e ∈ treeExpr t, units e ≤ (profile a).1 ∧ highest e ≤ (profile a).2 := by
    intro e h
    have E := foldMax 0 (List.mem_map.mpr ⟨e,h,rfl⟩ : units e ∈ (treeExpr t).map units)
    have H := foldMax 0 (List.mem_map.mpr ⟨e,h,rfl⟩ : highest e ∈ (treeExpr t).map highest)
    exact ⟨E,Nat.le_trans H (Nat.le_max_right _ _)⟩
  have words := shiftedPayload (bound C) t (profile a).1 (profile a).2 cap
  have X : R = tree (bound C) t := exactShape
  rw [← X] at words
  have hpeak : peak t ≤ (profile a).2 := Nat.le_max_left _ _
  have f := Nat.le_trans (peakShift (bound C) t) (Nat.add_le_add_left hpeak (bound C))
  rw [← X] at f
  refine ⟨?_,?_,?_⟩
  · intro e h
    obtain ⟨n,j⟩ := words e h
    exact ⟨n,by omega⟩
  · change peak R < _
    omega
  · have H := StockLiteralBitBound.uniform R (profile a).1 (1+bound C+(profile a).2) (fun e h => (words e h).1)
    have q : StockNumberProfileCore.cost R = StockPAProfileQuote.quote a := StockPAProfileQuote.exact C a
    rw [q] at H
    exact H

#print axioms peakShift
#print axioms shapeBound
end StockPABitPrototype
