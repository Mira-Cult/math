module

public import Krzyz.Select
public import Krzyz.GapRoots

/-!
# The normalized selection of §1

The only remaining input here is exclusion of interior roots for
perturbed maxima. Rotation preserves the objective and transports
the roots by multiplication by a unit.
-/

open Complex
@[expose] public section
noncomputable section
namespace Krzyz

structure Optimal (n N : ℕ) where
  f : ℂ → ℂ
  extremal : IsExtremal n f
  normalized : Normalized n f
  a : Atoms N f
  maximal : ∀ g, IsExtremal n g → Normalized n g →
    ∀ b : Atoms N g, b.objective n ≤ a.objective n
  circle : ∀ z, Phase.slope a n z = 0 → ‖z‖ = 1

variable {n N : ℕ}

theorem Optimal.gap (o : Optimal n N) (hn : 1 ≤ n) (hN : 1 ≤ N) {u v : ℝ}
    (hg : Phase.Gap o.a n u v) : ∃ x ∈ Set.Ioo u v, Phase.realSlope o.a n x = 0 :=
  hg.exists_slope_zero hn hN o.circle

namespace Trace

theorem exists_optimal_of_exclusion (hn : 1 ≤ n) (hN : N ≤ n)
    (hd : HasDegree n N) (hmin : ∀ k, 1 ≤ k → k ≤ n → HasDegree n k → N ≤ k)
    (hexcl : InteriorExclusion n N) : Nonempty (Optimal n N) := by
  obtain ⟨L, cut⟩ := exists_cutoff n
  obtain ⟨p, hp, hmax, hdev, hno⟩ := limit_selection cut hn hN hd hmin hexcl
  obtain ⟨he, -⟩ := extremal_of_gain_max cut hn hd hp hmax
  obtain ⟨c, hc, hf, h0⟩ := normalize_nodes hn he
  let v (j : Fin N) := p.1 j * c
  have hu (j) : ‖v j‖ = 1 := by simp only [v, norm_mul, hp.1, hc, one_mul]
  obtain ⟨hpos, hinj⟩ := support_full hN hu hp.2.1 hf h0 hmin
  let a : Atoms N (atomFn 1 v p.2) := ⟨v, hinj, hu, p.2, hpos, fun z _ => by
    simp only [atomFn, one_mul]; rfl⟩
  refine ⟨⟨_, hf, h0, a, ?_, ?_⟩⟩
  · intro g hg _ b
    exact hdev (b.node, b.mass) (cut.mem hn hg b) (max_of_representation hn hg b L)
  intro z hz
  have hz' : A n p.1 p.2 (c * z) = 0 := by
    change A n v p.2 z = 0 at hz
    simpa only [A, v, U, mul_assoc] using hz
  have h := A_zero_norm_one n p.1 p.2 hp.1 hno (c * z) hz'
  simpa [norm_mul, hc] using h

end Trace
end Krzyz
