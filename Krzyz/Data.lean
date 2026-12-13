module

public import Krzyz.Critical
public import Krzyz.Representatives
public import Krzyz.Fold
public import Krzyz.CompareData

/-!
# The concrete period attached to an atomic graph

The cut may be any boundary point at height zero. The model is
evaluated in the original coordinates, independently of that cut.
-/

open Set MeasureTheory
@[expose] public section
noncomputable section
namespace Krzyz.Phase.Graph.Reps

variable {N n : ℕ} {f : ℂ → ℂ} {a : Atoms N f} {g : Graph a n} (s : g.Reps)

def data (ψ : ℝ → ℝ) : Period N where
  domain := Ioc s.c (s.c + period n)
  measurable := measurableSet_Ioc
  pieces := s.pieces
  inside := s.inside
  isOpen := fun _ => isOpen_Ioo
  pairwise := s.pairwise
  ρ := g.ρ
  ψ := ψ
  H := fun i => Average.H (s.L i) (s.R i) (fun x => ψ x - Real.cos x)

theorem comparison {ψ : ℝ → ℝ} (hp : ∀ t, 0 ≤ ψ t)
    (hlower : ∀ l r x : ℝ, x ∈ Ioo l r →
      0 ≤ Average.correction (fun t => ψ t - Real.cos t) ψ l r x) :
    (s.data ψ).Comparison where
  density _ _ hx := g.ρ_pos (g.regular_above (s.positive hx))
  outside x _ := mul_nonneg (g.ρ_nonneg x) (hp x)
  lower i x hx := hlower (s.L i) (s.R i) x hx

end Krzyz.Phase.Graph.Reps
