namespace LaverTools.FiniteLD.Doubling

def FactorExpr.size : FactorExpr→Nat
  | .P | .Q | .I => 1
  | .app a b | .comp a b => 1+a.size+b.size

theorem FactorExpr.size_pos (e : FactorExpr) : 0<e.size := by
  cases e <;> simp [FactorExpr.size] <;> omega

/-- Explicit finite syntax roster. It deliberately overshoots the size
    bound (depth bounded by L suffices) but provably covers every term of
    tree size ≤L. The roster itself is executable. -/
def boundedFactorTerms : Nat→List FactorExpr
  | 0 => []
  | n+1 =>
      [.P,.Q,.I] ++
        (boundedFactorTerms n).flatMap (fun a =>
          (boundedFactorTerms n).flatMap (fun b => [.app a b,.comp a b]))

theorem boundedFactorTerms_complete (L : Nat) (e : FactorExpr) (he : e.size≤L) :
    e∈boundedFactorTerms L := by
  induction L generalizing e with
  | zero => have h := e.size_pos; omega
  | succ L ih =>
    cases e with
    | P => simp [boundedFactorTerms]
    | Q => simp [boundedFactorTerms]
    | I => simp [boundedFactorTerms]
    | app a b =>
      change 1+a.size+b.size≤L+1 at he
      have ha := ih a (by omega)
      have hb := ih b (by omega)
      apply List.mem_append_right
      apply List.mem_flatMap.mpr
      refine ⟨a,ha,?_⟩
      apply List.mem_flatMap.mpr
      exact ⟨b,hb,by simp⟩
    | comp a b =>
      change 1+a.size+b.size≤L+1 at he
      have ha := ih a (by omega)
      have hb := ih b (by omega)
      apply List.mem_append_right
      apply List.mem_flatMap.mpr
      refine ⟨a,ha,?_⟩
      apply List.mem_flatMap.mpr
      exact ⟨b,hb,by simp⟩

/-- Uniform cutoff for an explicit finite list of arbitrary eventual
    predicates, by finite maximum selection and no compactness theorem. -/
theorem finite_uniform_cut {α : Type} (xs : List α) (P : α→Nat→Prop)
    (h : ∀ x∈xs, ∃ N, ∀ n, N≤n → P x n) :
    ∃ B, ∀ n, B≤n → ∀ x∈xs, P x n := by
  induction xs with
  | nil => exact ⟨0,by simp⟩
  | cons x xs ih =>
    obtain ⟨N,hN⟩ := h x (by simp)
    obtain ⟨B,hB⟩ := ih (fun y hy => h y (by simp [hy]))
    refine ⟨max N B,?_⟩
    intro n hn y hy
    simp only [List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact hN n (by omega)
    · exact hB n (by omega) y hy

/-- Unboundedness of the minimum canonical high-factor witness complexity,
    expressed without presuming totality of the minimum. For every size
    bound L, one finite level B (and every larger level) excludes all
    witness pairs with combined syntax size ≤L. All finite quantities use
    the exact classical Laver tables and the original stop-at-zero pair. -/
theorem canonical_factor_no_bounded_witness (h : LT) (L : Nat) :
    ∃ B, 2≤B ∧ ∀ n, B≤n → ∀ e f : FactorExpr,
      e.size+f.size≤L → ¬FiniteFactorWitness n e f := by
  let xs := boundedFactorTerms L
  have hrow : ∀ e∈xs, ∃ B, ∀ n, B≤n → ∀ f∈xs, ¬FiniteFactorWitness n e f := by
    intro e _
    exact finite_uniform_cut xs (fun f n => ¬FiniteFactorWitness n e f)
      (fun f _ => fixed_pair_eventually_excluded h e f)
  obtain ⟨B,hB⟩ := finite_uniform_cut xs (fun e n => ∀ f∈xs, ¬FiniteFactorWitness n e f) hrow
  refine ⟨max 2 B,by omega,?_⟩
  intro n hn e f hs
  have he := boundedFactorTerms_complete L e (by omega)
  have hf := boundedFactorTerms_complete L f (by omega)
  exact hB n (by omega) e he f hf

def FactorMinimumSpec (n m : Nat) : Prop :=
    (∃ e f, FiniteFactorWitness n e f ∧ e.size+f.size=m) ∧
    ∀ e f, FiniteFactorWitness n e f → m≤e.size+f.size

/-- If the minimum exists at each level, the previous theorem gives the
    requested minimum sequence's unboundedness. This corollary keeps the
    finite witness-existence premise explicit, because it is a separate
    theorem in the handwritten development. -/
theorem canonical_factor_minimum_unbounded (h : LT) (m : Nat→Nat)
    (hm : ∀ n, 2≤n → FactorMinimumSpec n (m n)) :
    ∀ L, ∃ B, 2≤B ∧ ∀ n, B≤n → L<m n := by
  intro L
  obtain ⟨B,hB,hno⟩ := canonical_factor_no_bounded_witness h L
  refine ⟨B,hB,?_⟩
  intro n hn
  obtain ⟨e,f,hw,hs⟩ := (hm n (by omega)).1
  by_cases hc : L<m n
  · exact hc
  · exact False.elim (hno n hn e f (by omega) hw)

#print axioms boundedFactorTerms_complete
#print axioms finite_uniform_cut
#print axioms canonical_factor_no_bounded_witness
#print axioms canonical_factor_minimum_unbounded
end LaverTools.FiniteLD.Doubling
