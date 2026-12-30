import SourceProofTransport.Calculus.GentzenEagerPairSIngress

namespace Aperture.Pure.Oracle.EagerPairIngress
open Aperture.Pure

/-- Selected lambda-only evaluation. Its cost counts machine transitions,
not judgments, so done is not a paid row. -/
inductive QuietValue : S → Locals → Value → Nat → Prop where
  | var {ρ i} : QuietValue (.var i) ρ (ρ i) 1
  | lam {ρ b} : QuietValue (.lam b) ρ (.clos b ρ) 1
  | app {ρ σ f a m u v p q r} :
      QuietValue f ρ (.clos m σ) p →
      QuietValue a ρ u q →
      QuietValue m (extend u σ) v r →
      QuietValue (.app f a) ρ v (p+q+r+4)

theorem QuietValue.exactSpan {m ρ v n} (h : QuietValue m ρ v n) (k : Stack) :
    Span (.eval m ρ k) n (.ret v k) := by
  induction h generalizing k with
  | var => exact .cons .var .nil
  | lam => exact .cons .lam .nil
  | @app ρ σ f a m u v p q r _ _ _ hf ha hb =>
    have recBody := hb k
    have beta := Span.cons QuietStep.beta recBody
    have sel := Span.cons QuietStep.fn beta
    have arg := (ha (.fn (.clos m σ) k)).append sel
    have fromF := (hf (.arg a ρ k)).append (.cons .arg arg)
    have all := Span.cons QuietStep.app fromF
    simpa only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using all

theorem QuietValue.actualRuns {m ρ v n} (h : QuietValue m ρ v n) :
    Runs (.eval m ρ .done) .leaf :=
  (h.exactSpan .done).prepend .done

/-- The arithmetic in the syntactic normal-form ceiling is independent
of the partial runtime or of the observed result. -/
def expandOne (n : Nat) : Nat := 2 * n*n

def iterateNat (f : Nat → Nat) : Nat → Nat → Nat
  | 0,x => x
  | n+1,x => f (iterateNat f n x)

def growth (n : Nat) : Nat := iterateNat expandOne n n

def sourceCeiling (degrees nodes : Nat) : Nat := iterateNat growth degrees nodes

theorem growth_mono_arg {a b : Nat} (h : a ≤ b) : expandOne a ≤ expandOne b :=
  Nat.mul_le_mul (Nat.mul_le_mul_left 2 h) h

theorem expandOne_inflates (n : Nat) : n ≤ expandOne n := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ n =>
    have h := Nat.mul_le_mul_right (n+1) (show 1 ≤ 2*(n+1) by omega)
    simpa [expandOne] using h

theorem iterate_expand_count {m n : Nat} (h : m ≤ n) (x : Nat) :
    iterateNat expandOne m x ≤ iterateNat expandOne n x := by
  obtain ⟨j,eq⟩ := Nat.exists_eq_add_of_le h
  rw [eq]
  clear h eq
  induction j with
  | zero => exact Nat.le_refl _
  | succ j ih =>
    exact Nat.le_trans ih (expandOne_inflates _)

theorem growStage {m n : Nat} (h : m ≤ n) : iterateNat expandOne m n ≤ growth n :=
  iterate_expand_count h n

#print axioms QuietValue.exactSpan
#print axioms QuietValue.actualRuns
#print axioms growStage
end Aperture.Pure.Oracle.EagerPairIngress
