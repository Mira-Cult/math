import OriginalSeedRecoder.Arithmetic.PRALoop

/-! Failure selection in *arbitrary* PRA models. A recursion on printed
trees usually changes a parameter (cutoff, substitution, context). To
avoid induction on a universal formula over all parameters, include the
current parameter in a single instance code and select one failing
child. Ranks measure the original subtree, never its parameter. -/
namespace Aperture.PRA.Finite
open Bridge Code

variable {M : Type} [Ops M] [Model M]

theorem noFailure (rank test next : PR 1)
    (propagate : ∀ u : M, at1 test u ≠ O →
      at1 test (at1 next u) ≠ O ∧ at1 rank (at1 next u) <ₚ at1 rank u) :
    ∀ u : M, at1 test u = O := by
  intro u
  by_cases hu : at1 test u = O
  · exact hu
  · have h : ∀ i : M, at1 test (run next i u) ≠ O ∧
        i ⊕ₚ at1 rank (run next i u) ≤ₚ at1 rank u := by
      refine Model.induction _ (by pra_matrix) ?_ ?_
      · rw [runZ,addZero]; exact ⟨hu,leR _⟩
      · intro i e
        obtain ⟨hn,lt⟩ := propagate _ e.1
        rw [runS]
        refine ⟨hn,leTrans ?_ e.2⟩
        rw [addSucc,← addS]
        exact leAddLeft i lt
    have bad := leTrans (leParts _ _) (h (S (at1 rank u))).2
    exact False.elim (notLT _ bad)

/-- Select the first strictly smaller instance failing the test. -/
def pick (rank test : PR 1) : List (PR 1) → PR 1
  | [] => .proj 0
  | f::fs =>
    let smaller := sub (inc (one rank f)) rank
    let rest := pick rank test fs
    chooseZero smaller (eqIf (one test f) (constant 1) rest f) rest

theorem picked {rank test f : PR 1} {fs : List (PR 1)} {u : M}
    (hf : f ∈ fs) (smaller : at1 rank (at1 f u) <ₚ at1 rank u)
    (fails : at1 test (at1 f u) ≠ O) :
    at1 test (at1 (pick rank test fs) u) ≠ O ∧
      at1 rank (at1 (pick rank test fs) u) <ₚ at1 rank u := by
  induction fs with
  | nil => contradiction
  | cons g gs ih =>
    have tail : (at1 rank (at1 g u) <ₚ at1 rank u → at1 test (at1 g u) = O) →
        at1 test (at1 (pick rank test gs) u) ≠ O ∧
          at1 rank (at1 (pick rank test gs) u) <ₚ at1 rank u := by
      intro hg
      rcases List.mem_cons.mp hf with e|e
      · subst g; exact False.elim (fails (hg smaller))
      · exact ih e
    let a := push u Fin.elim0
    unfold at1
    simp only [pick,chooseE,subE,incE,oneE]
    by_cases sm : at1 rank (at1 g u) <ₚ at1 rank u
    · rw [show S (at1 rank (eval g a)) ⊖ₚ eval rank a = Z from sm, condZ]
      by_cases ok : at1 test (at1 g u) = O
      · rw [eqIfSame]; exact tail (fun _ => ok)
        rw [oneE,constE]; exact ok
      · rw [eqIfDiff]; exact ⟨ok,sm⟩
        rw [oneE,constE]; exact ok
    · rw [condNZ (show S (at1 rank (eval g a)) ⊖ₚ eval rank a ≠ Z from sm)]
      exact tail (fun h => False.elim (sm h))

theorem treeInduction (rank test : PR 1) (children : List (PR 1))
    (step : ∀ u : M, (∀ f ∈ children, at1 rank (at1 f u) <ₚ at1 rank u →
      at1 test (at1 f u) = O) → at1 test u = O) : ∀ u : M, at1 test u = O := by
  apply noFailure rank test (pick rank test children)
  intro u hu
  apply Classical.byContradiction
  intro hn
  apply hu
  apply step
  intro f hf lt
  by_cases e : at1 test (at1 f u) = O
  · exact e
  · exact False.elim (hn (picked hf lt e))

#print axioms treeInduction
end Aperture.PRA.Finite
