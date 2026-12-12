module

public import Krzyz.Feasible
public import Krzyz.Cutoff
public import Krzyz.ClosedRoots

/-!
# Selection on the compact set of atomic parameters

The primary maximum has strict slack in the mass constraint, and it
uses every atom. Thus a convergent subsequence of perturbed maxima
eventually stays in the region where we can vary every parameter.
-/

open Set Filter Topology Complex
@[expose] public section
noncomputable section
namespace Krzyz.Trace

variable {N n : ℕ} {L : ℝ} {f : ℂ → ℂ} {p : Params N}

/-- Uniformly exclude the artificial boundary of the parameter space. -/
def Cutoff (n : ℕ) (L : ℝ) : Prop :=
  ∀ (N : ℕ) (v : Fin N → ℂ) (m : Fin N → ℝ),
    (∀ j, ‖v j‖ = 1) → (∀ j, 0 ≤ m j) →
    L ≤ ∑ j, m j → gain n (v, m) < 2 / Real.exp 1

lemma exists_cutoff (n : ℕ) : ∃ L : ℝ, Cutoff n L := by
  obtain ⟨L, -, h⟩ := atomFn_mass_cutoff n
  exact ⟨L, fun N v m => h N 1 v m norm_one⟩

lemma continuous_gain (n N : ℕ) : Continuous (gain (N := N) n) :=
  ((continuous_atomFn_coeff N n).comp
    ((continuous_const (y := (1 : ℂ))).prodMk (continuous_id (X := Params N)))).norm

lemma Cutoff.mem (h : Cutoff n L) (hn : 1 ≤ n) (hf : IsExtremal n f) (a : Atoms N f) :
    (a.node, a.mass) ∈ domain N L := by
  refine ⟨a.unit, fun j => (a.positive j).le, le_of_not_gt fun hlt => ?_⟩
  have hsmall := h N a.node a.mass a.unit (fun j => (a.positive j).le) hlt.le
  rw [gain_of_representation a] at hsmall
  exact hsmall.not_ge (lower_of_extremal hn hf)

lemma gain_le (hn : 1 ≤ n) (hf : IsExtremal n f) (hp : p ∈ domain N L) :
    gain n p ≤ ‖coeff n f‖ := by
  by_cases hm : ∃ j, 0 < p.2 j
  · exact hf.2 _ (atomFn_admissible 1 p.1 p.2 norm_one hp.1 hp.2.1 hm)
  push Not at hm
  have hz : p.2 = 0 := funext fun j => (hm j).antisymm (hp.2.1 j)
  rw [← Prod.mk.eta (p := p), hz, gain_zero hn]
  exact norm_nonneg _

theorem max_of_representation (hn : 1 ≤ n) (hf : IsExtremal n f) (a : Atoms N f) (L : ℝ) :
    IsMaxOn (gain n) (domain N L) (a.node, a.mass) := by
  refine isMaxOn_iff.mpr (fun q hq => ?_)
  rw [gain_of_representation a]
  exact gain_le hn hf hq

lemma extremal_of_gain_max (cut : Cutoff n L) (hn : 1 ≤ n) (hd : HasDegree n N)
    (hp : p ∈ domain N L) (hmax : IsMaxOn (gain n) (domain N L) p) :
    IsExtremal n (atomFn 1 p.1 p.2) ∧ (∑ j, p.2 j) < L := by
  obtain ⟨g, hg, -, ⟨b⟩⟩ := hd
  have hle : ‖coeff n g‖ ≤ gain n p :=
    (gain_of_representation b n).symm.le.trans (hmax (cut.mem hn hg b))
  have hlower := (lower_of_extremal hn hg).trans hle
  have hm : ∃ j, 0 < p.2 j := by
    by_contra! h
    have hz : p.2 = 0 := funext fun j => (h j).antisymm (hp.2.1 j)
    have he : gain n p = 0 := by
      change gain n (p.1, p.2) = 0
      rw [hz, gain_zero hn]
    exact (show 0 < 2 / Real.exp 1 by positivity).not_ge (hlower.trans_eq he)
  exact ⟨⟨atomFn_admissible 1 p.1 p.2 norm_one hp.1 hp.2.1 hm,
    fun g' hg' => (hg.2 g' hg').trans hle⟩,
    lt_of_not_ge fun h => (cut N p.1 p.2 hp.1 hp.2.1 h).not_ge hlower⟩

/-- The minimum degree condition rules out a limit with inactive nodes.
We rotate first to put our extremizer in the class defining the degree. -/
lemma interior_of_gain_max (cut : Cutoff n L) (hn : 1 ≤ n) (hN : N ≤ n)
    (hd : HasDegree n N) (hmin : ∀ k, 1 ≤ k → k ≤ n → HasDegree n k → N ≤ k)
    (hp : p ∈ domain N L) (hmax : IsMaxOn (gain n) (domain N L) p) :
    (∀ j, 0 < p.2 j) ∧ (∑ j, p.2 j) < L := by
  obtain ⟨he, hL⟩ := extremal_of_gain_max cut hn hd hp hmax
  obtain ⟨c, hc, hf, h0⟩ := normalize_nodes hn he
  have hu : ∀ j, ‖p.1 j * c‖ = 1 := fun j => by rw [norm_mul, hp.1, hc, one_mul]
  exact ⟨(support_full hN hu hp.2.1 hf h0 hmin).1, hL⟩

end Krzyz.Trace
