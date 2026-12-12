module

public import Krzyz.Choose
public import Krzyz.Sequence

/-!
# Passing the zero restriction to a selected extremizer

We only need to control the roots at perturbed maxima with all masses
positive and the upper mass constraint inactive. No uniform claim over
all small perturbations is needed.
-/

open Set Filter Topology Complex
@[expose] public section
noncomputable section
namespace Krzyz.Trace

variable {N n : ℕ} {L : ℝ}

/-- The conclusion of the trace argument, before passing to the limit. -/
def InteriorExclusion (n N : ℕ) : Prop :=
  ∀ {L δ : ℝ} {p : Params N}, 0 < δ → IsMaxOn (perturbed n δ) (domain N L) p →
    (∀ j, ‖p.1 j‖ = 1) → (∀ j, 0 < p.2 j) → (∑ j, p.2 j) < L →
    ∀ z : ℂ, ‖z‖ < 1 → A n p.1 p.2 z ≠ 0

theorem limit_selection (cut : Cutoff n L) (hn : 1 ≤ n) (hN : N ≤ n)
    (hd : HasDegree n N) (hmin : ∀ k, 1 ≤ k → k ≤ n → HasDegree n k → N ≤ k)
    (hexcl : InteriorExclusion n N) :
    ∃ p ∈ domain N L, IsMaxOn (gain n) (domain N L) p ∧
      (∀ q ∈ domain N L, IsMaxOn (gain n) (domain N L) q → deviation n q ≤ deviation n p) ∧
      ∀ z : ℂ, ‖z‖ < 1 → A n p.1 p.2 z ≠ 0 := by
  have hne : (domain N L).Nonempty := by
    obtain ⟨f, hf, -, ⟨a⟩⟩ := hd
    exact ⟨(a.node, a.mass), cut.mem hn hf a⟩
  obtain ⟨y, p, t, hy, hgain, hdev, hlim, hp, ht, hpmax⟩ :=
    Perturb.on_compact_set (compact_domain N L) hne (continuous_gain n N)
      (continuous_deviation n N)
  refine ⟨y, hy, hgain, hdev, ?_⟩
  obtain ⟨hi, hs⟩ := interior_of_gain_max cut hn hN hd hmin hy hgain
  have hv (j : Fin N) : Tendsto (fun k => (p k).1 j) atTop (𝓝 (y.1 j)) :=
    ((continuous_apply j).comp continuous_fst).tendsto y |>.comp hlim
  have hm (j : Fin N) : Tendsto (fun k => (p k).2 j) atTop (𝓝 (y.2 j)) :=
    ((continuous_apply j).comp continuous_snd).tendsto y |>.comp hlim
  have hmpos : ∀ᶠ k in atTop, ∀ j, 0 < (p k).2 j :=
    eventually_all.mpr fun j => (hm j).eventually (lt_mem_nhds (hi j))
  have hsum : Tendsto (fun k => ∑ j, (p k).2 j) atTop (𝓝 (∑ j, y.2 j)) :=
    tendsto_finsetSum _ fun j _ => hm j
  apply A_no_interior_zero_limit n hn (fun k => (p k).1)
    (fun k => (p k).2) y.1 y.2 (fun k => (hp k).1) hv hm
  filter_upwards [hmpos, hsum.eventually (gt_mem_nhds hs)] with k hk hlt
  exact hexcl (ht k) (hpmax k) (hp k).1 hk hlt

end Krzyz.Trace
