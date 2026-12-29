import FiniteOrderAnalysis.Internal.ApertureTierShell

/-! A common finite-grade envelope linear in the written height of the
compiled typing and the two fixed relation-dependent costs. This is not a
linearity claim about the node count of the original proof. -/
namespace Aperture.Tier.Source.Target
open Bridge Descent
open Native.Ask (libraryCost report)
open Pure.Online (library)

variable {n : Nat} (i : Input n)

/-- The latter two charges depend on the relation only, not the proof
or the finite calculus in which that proof happened to be submitted. -/
def fieldHeight : Nat :=
  max (report (proofTerm i).typed) (max (consumer i.code) (libraryCost false (library i.code)))

theorem range :
    3 * fieldHeight i + 6 ≤ (budget i).2 ∧ (budget i).2 ≤ 24 * fieldHeight i + 111 := by
  have cost := widthRange i
  dsimp only at cost
  rw [writtenLedger] at cost
  unfold fieldHeight
  omega

/-- A single pair for all admitted proofs with the two stated bounds.
Re-admit the program at this width; no monotonicity of the private
clock in either parameter is used. Pulse-free observations agree by
the reader theorem. -/
theorem family {m H : Nat} (three : 3 ≤ m) (levels : n ≤ m) (h : fieldHeight i ≤ H) :
    Tree.Below (tree i false) (Graded.cap (m-2) (24*H+111) false) := by
  have g : Factor.used (typed i).proof ≤ m-2 := by
    rw [gradeEq]
    have v := gradeBound i
    unfold ceiling at v
    omega
  have d : guardFor (typed i).proof ≤ 24*H+111 := by
    rw [widthEq]
    exact Nat.le_trans (range i).2 (Nat.add_le_add_right (Nat.mul_le_mul_left 24 h) 111)
  rw [reader,← Native.Ask.reader (library i.code) (oracle i) d]
  exact (bounded (typed i).proof g d).2.2.2.1

theorem familyOrder {m H : Nat} (three : 3 ≤ m) (levels : n ≤ m) (h : fieldHeight i ≤ H)
    (E : Order) (same : ∀ y x, test i.code y x = 1 ↔ E.lt y x) :
    Tree.Below (descent E) (Graded.Q (m-2) false (24*H+111)) ∧
    ¬ Tree.Below (Graded.Q (m-2) false (24*H+112)) (descent E) := by
  have use := family i three levels h
  rw [(orderCap i E same).1] at use
  have upper := Tree.trans use (Graded.capQ _ _ _)
  exact ⟨upper,fun lower => (Graded.increasing _ _ _).2 (Tree.trans lower upper)⟩

end Aperture.Tier.Source.Target
