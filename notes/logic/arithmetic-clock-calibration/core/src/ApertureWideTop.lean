import ApertureWideLiteral

/-! Sanity check: adding the root back to the *linear order* adds
exactly one, even though the game's own tree already contains it. -/
namespace Aperture.Graded.Wide
open Aperture.KB Aperture.Descent Aperture.Tree

noncomputable def rooted := KB.order (capOmega true)

theorem last (n : Nat) : rooted.lt (n+1) 0 := by
  change earlier (capOmega true) (n+1) 0 = true
  simp [earlier,unpack,valid,before]

theorem noFirst (n : Nat) : ¬rooted.lt 0 n := by
  cases n with
  | zero => exact rooted.irrefl _
  | succ n => exact fun h => rooted.irrefl _ (rooted.trans h (last n))

theorem kept (n : Nat) : Same (check literalOrder n) (check rooted (n+1)) := by
  induction n using literalOrder.wf.induction with
  | h n ih =>
    rw [checkEq literalOrder, checkEq rooted]
    constructor
    · intro x
      refine ⟨x+1,?_⟩
      dsimp only
      by_cases e : literalOrder.lt x n
      · rw [ite_eq_left e,ite_eq_left (show rooted.lt (x+1) (n+1) from e)]
        exact (ih x e).1
      · rw [ite_eq_right e]; trivial
    · intro y
      cases y with
      | zero =>
        refine ⟨0,?_⟩
        dsimp only
        rw [ite_eq_right (noFirst _)]; trivial
      | succ x =>
        refine ⟨x,?_⟩
        dsimp only
        by_cases e : rooted.lt (x+1) (n+1)
        · rw [ite_eq_left e,ite_eq_left (show literalOrder.lt x n from e)]
          exact (ih x e).2
        · rw [ite_eq_right e]; trivial

theorem topCut : Same (descent literalOrder) (check rooted 0) := by
  rw [checkEq rooted]
  constructor
  · intro x
    refine ⟨x+1,?_⟩
    dsimp only
    rw [ite_eq_left (last x)]
    exact (kept x).1
  · intro y
    cases y with
    | zero =>
      refine ⟨0,?_⟩
      dsimp only
      rw [ite_eq_right (noFirst _)]; trivial
    | succ x =>
      refine ⟨x,?_⟩
      dsimp only
      rw [ite_eq_left (last x)]
      exact (kept x).2

theorem oneMoreRoot :
    Same (descent rooted) (Tree.node fun _ => descent literalOrder) := by
  constructor
  · intro i
    refine ⟨0,?_⟩
    dsimp only
    cases i with
    | zero => exact topCut.2
    | succ n => exact Tree.trans (kept n).2 (child (check literalOrder) n)
  · exact fun _ => ⟨0,topCut.1⟩

theorem extraRoot : Earlier (descent literalOrder) (descent rooted) :=
  fun h => Tree.strict (fun _ : Nat => descent literalOrder) 0 (Tree.trans oneMoreRoot.2 h)

#print axioms oneMoreRoot
#print axioms extraRoot
end Aperture.Graded.Wide
