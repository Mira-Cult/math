module

public import Krzyz.Stationary
public import Krzyz.Deficit
public import Krzyz.Model
public import Krzyz.Recover

/-!
# The upper bound and the equality reduction

The two roles of the inverse phase construction are separate. Its weak
comparison at one maximizer bounds all coefficients. Its strictness and
the recovery argument for the selected configuration are needed for the
equality statement about *all* maximizers.

The theorem in Krzyz.Conclusion supplies the hypotheses from finite
Taylor data and the period construction.
-/

@[expose] public section
noncomputable section
namespace Krzyz

variable {n N : ℕ} {f : ℂ → ℂ}

theorem lower_of_extremal (hn : 1 ≤ n) (hf : IsExtremal n f) :
    2 / Real.exp 1 ≤ ‖coeff n f‖ := by
  have hr : IsRotation n (model n 1 1) :=
    ⟨1, 1, norm_one, norm_one, fun _ _ => rfl⟩
  exact (norm_coeff_of_rotation hn hr).symm.le.trans
    (hf.2 _ (model_admissible hn norm_one norm_one))

/-- For the upper bound the proof only needs the weak signs at one maximum. -/
theorem bound_of_maximizer (hn : 1 ≤ n) (hf : IsExtremal n f)
    (p : Period N) (m : p.Moments n ‖coeff n f‖) (c : p.Comparison)
    {g : ℂ → ℂ} (hg : Admissible g) : ‖coeff n g‖ ≤ 2 / Real.exp 1 :=
  (hf.2 g hg).trans (p.bound hn m c)

/-- A normalized maximizer has a representation with precisely N atoms. -/
def HasDegree (n N : ℕ) : Prop :=
  ∃ f, IsExtremal n f ∧ Normalized n f ∧ Nonempty (Atoms N f)

/-- The analytic atomic representation needed for equality, for each
individual extremizer. Domination by another configuration is insufficient. -/
def RepresentsMaxima (n : ℕ) : Prop :=
  ∀ g, IsExtremal n g → Normalized n g →
    ∃ k, 1 ≤ k ∧ k ≤ n ∧ Nonempty (Atoms k g)

/-- Inputs sought from the inverse phase construction at *minimum* degree.
The perturbation must select a maximum of H. The last implication requires
matching the intervals in §7 and supplying their branch data. -/
structure Selected (n N : ℕ) where
  f : ℂ → ℂ
  extremal : IsExtremal n f
  normalized : Normalized n f
  a : Atoms N f
  maximal : ∀ g, IsExtremal n g → Normalized n g →
    ∀ b : Atoms N g, b.objective n ≤ a.objective n
  p : Period N
  moments : p.Moments n ‖coeff n f‖
  comparison : p.Comparison
  patches : p.ModelPatches n
  matchArcs : ∀ hn : 1 ≤ n, N = n → p.outside = 0 →
    (∀ i, ∀ x ∈ p.pieces i, p.K i x = 0) →
    ∃ X W, Phase.IsPrimary a n X ∧ Phase.IsPrimary (Phase.modelAtoms hn) n W ∧
      HalfPlane.Matched (X - W) (Phase.period n)

/-- Equality of the masses is a consequence of the matching data. -/
theorem Selected.recover (s : Selected n N) (hn : 1 ≤ n) (he : N = n) (ho : s.p.outside = 0)
    (ht : ∀ i, ∀ x ∈ s.p.pieces i, s.p.K i x = 0) :
    ∀ i, s.a.mass i = 1 / (n : ℝ) := by
  obtain ⟨X, W, ha, hb, hm⟩ := s.matchArcs hn he ho ht
  exact Phase.recover_masses hn ha hb hm

theorem Selected.minimum_eq (s : Selected n N) (hn : 1 ≤ n) (hN : N ≤ n) : N = n :=
  hN.antisymm (s.p.full_degree hn s.moments s.comparison s.patches
    (lower_of_extremal hn s.extremal))

/-- The objective transfers the selected masses to *every* normalized
maximizer of full degree, without assuming its inverse phase has the same
decomposition. -/
theorem Selected.masses (s : Selected n n) (hn : 1 ≤ n)
    (hf : IsExtremal n f) (hnorm : Normalized n f) (b : Atoms n f) :
    ∀ j, b.mass j = 1 / (n : ℝ) := by
  obtain ⟨ho, ht⟩ := s.p.tight hn s.moments s.comparison s.patches.continuous
    (lower_of_extremal hn s.extremal)
  have hm := s.recover hn rfl ho ht
  have he : s.a.objective n = 0 := by simp [Atoms.objective, hm]
  exact b.equal_masses ((s.maximal f hf hnorm b).trans_eq he)

theorem minimum_degree (hn : 1 ≤ n) (hex : ∃ f, IsExtremal n f)
    (hr : RepresentsMaxima n) :
    ∃ N, 1 ≤ N ∧ N ≤ n ∧ HasDegree n N ∧
      ∀ k, 1 ≤ k → k ≤ n → HasDegree n k → N ≤ k := by
  classical
  obtain ⟨f, hf⟩ := hex
  obtain ⟨ζ, c, _, _, he, hnrm⟩ := exists_normalization hn hf
    ((show 0 < 2 / Real.exp 1 by positivity).trans_le (lower_of_extremal hn hf))
  obtain ⟨k, hk, hkn, ha⟩ := hr _ he hnrm
  have h : ∃ k, 1 ≤ k ∧ k ≤ n ∧ HasDegree n k :=
    ⟨k, hk, hkn, _, he, hnrm, ha⟩
  obtain ⟨h1, h2, h3⟩ := Nat.find_spec h
  exact ⟨Nat.find h, h1, h2, h3, fun _ h₁ h₂ h₃ => Nat.find_min' h ⟨h₁, h₂, h₃⟩⟩

def PhaseConstruction (n : ℕ) : Prop :=
  ∀ N, 1 ≤ N → N ≤ n → HasDegree n N →
    (∀ k, 1 ≤ k → k ≤ n → HasDegree n k → N ≤ k) → Nonempty (Selected n N)

theorem conclusion_of_phase (hn : 1 ≤ n)
    (hex : ∃ f, IsExtremal n f) (hr : RepresentsMaxima n) (phase : PhaseConstruction n)
    (hf : Admissible f) : ‖coeff n f‖ ≤ 2 / Real.exp 1 ∧
      (‖coeff n f‖ = 2 / Real.exp 1 ↔ IsRotation n f) := by
  obtain ⟨N, hpos, hle, hdeg, hmin⟩ := minimum_degree hn hex hr
  obtain ⟨s⟩ := phase N hpos hle hdeg hmin
  have hN := s.minimum_eq hn hle
  subst N
  have hub {g} (hg : Admissible g) :=
    bound_of_maximizer hn s.extremal s.p s.moments s.comparison hg
  refine ⟨hub hf, ?_, norm_coeff_of_rotation hn⟩
  intro he
  have hfe : IsExtremal n f := ⟨hf, fun g hg => (hub hg).trans_eq he.symm⟩
  obtain ⟨ζ, c, hζ, hc, hext, hnrm⟩ := exists_normalization hn hfe (by rw [he]; positivity)
  apply rotation_of_example hn hζ hc
  obtain ⟨k, hk, hkn, ⟨b⟩⟩ := hr _ hext hnrm
  have hkn' := hkn.antisymm (hmin k hk hkn ⟨_, hext, hnrm, ⟨b⟩⟩)
  subst k
  exact rigidity_of_masses hn hext hnrm b (s.masses hn hext hnrm b)
    ((hub hext.1).antisymm (lower_of_extremal hn hext))

end Krzyz
