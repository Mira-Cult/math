import Actual
import Krzyz.Conclusion

/-!
# Checking the formal conclusion against the series formulation

The two directions of `port` use the two Taylor series lemmas in `Actual`.
To pass from the coefficient inequality with its equality criterion to an
attained maximum we also use the separately proved `Krzyz.model_admissible`.
No bound or extremizer hypothesis is needed for that step.
-/

noncomputable section
namespace Independent

def Convention (weak : Bool) (F : ℂ → ℂ) : Prop :=
  if weak then Krzyz.Published.Class F else Krzyz.Admissible F

theorem from_class {weak : Bool} {a : ℕ → ℂ} {f : Disc → ℂ} (h : Class weak a f) :
    Convention weak (extend f) ∧ a = coeffs (extend f) := by
  obtain ⟨hF, ha⟩ := of_series (F := extend f) (a := a) (by rw [res_extend]; exact h.1)
  refine ⟨?_, ha⟩
  cases weak <;> refine ⟨hF, fun z hz => ?_⟩ <;>
    have hz' := mem.mp hz <;>
    obtain ⟨hz₀, hz₁⟩ := h.2 ⟨z, hz'⟩ <;>
    rw [extend, dite_eq_left hz'] <;> exact ⟨norm_pos_iff.mpr hz₀, hz₁⟩

theorem to_class {weak : Bool} {F : ℂ → ℂ} (h : Convention weak F) :
    Class weak (coeffs F) (res F) := by
  cases weak
  · change Krzyz.Admissible F at h
    refine ⟨of_holomorphic h.1, fun z => ?_⟩
    obtain ⟨hp, hb⟩ := h.2 _ (mem.mpr z.property)
    exact ⟨norm_pos_iff.mp hp, hb⟩
  · change Krzyz.Published.Class F at h
    refine ⟨of_holomorphic h.1, fun z => ?_⟩
    obtain ⟨hp, hb⟩ := h.2 _ (mem.mpr z.property)
    exact ⟨norm_pos_iff.mp hp, hb⟩

theorem model_eq (n : ℕ) (u v : ℂ) : res (Krzyz.model n u v) = exampleFn n u v := by
  funext z
  unfold res exampleFn Krzyz.model
  rw [← neg_div, neg_sub, add_comm (1 : ℂ)]

theorem same_rotations (n : ℕ) (F : ℂ → ℂ) :
    Krzyz.IsRotation n F ↔ ∃ u v : ℂ, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ res F = exampleFn n u v := by
  constructor
  · rintro ⟨u, v, hu, hv, h⟩
    refine ⟨u, v, hu, hv, ?_⟩
    rw [← model_eq]
    exact funext fun z => h (mem.mpr z.property)
  · rintro ⟨u, v, hu, hv, h⟩
    rw [← model_eq] at h
    exact ⟨u, v, hu, hv, fun z hz => congrFun h ⟨z, mem.mp hz⟩⟩

def Bound (weak : Bool) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ F : ℂ → ℂ, Convention weak F →
    ‖coeffs F n‖ ≤ 2 / Real.exp 1 ∧
      (‖coeffs F n‖ = 2 / Real.exp 1 ↔ Krzyz.IsRotation n F)

theorem port (weak : Bool) : ClassicalStatement weak ↔ Bound weak := by
  constructor
  · intro result n hn F hF
    rw [same_rotations]
    exact (result n hn).2.1 _ _ (to_class hF)
  · intro result n hn
    have all_f (a : ℕ → ℂ) (f : Disc → ℂ) (h : Class weak a f) :
        ‖a n‖ ≤ 2 / Real.exp 1 ∧ (‖a n‖ = 2 / Real.exp 1 ↔
          ∃ u v : ℂ, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ f = exampleFn n u v) := by
      obtain ⟨hF, ha⟩ := from_class h
      have out := result n hn (extend f) hF
      rw [same_rotations, res_extend, ← ha] at out
      exact out
    have attain (u v : ℂ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
        ∃ a : ℕ → ℂ, Class weak a (exampleFn n u v) ∧ ‖a n‖ = 2 / Real.exp 1 := by
      have had := Krzyz.model_admissible hn hu hv
      have con : Convention weak (Krzyz.model n u v) := by
        cases weak
        · exact had
        · exact Krzyz.Published.of_admissible had
      have cl := to_class con
      rw [model_eq] at cl
      exact ⟨_, cl, (all_f _ _ cl).2.mpr ⟨u, v, hu, hv, rfl⟩⟩
    have hmax : IsGreatest (Values weak n) (2 / Real.exp 1) := by
      obtain ⟨a, ha, he⟩ := attain 1 1 norm_one norm_one
      refine ⟨⟨a, _, ha, he⟩, ?_⟩
      rintro _ ⟨b,g,hg,rfl⟩
      exact (all_f b g hg).1
    exact ⟨⟨hmax.csSup_eq, hmax⟩, all_f, attain⟩

theorem strict_equiv : ClassicalStatement false ↔ Krzyz.Conjecture := port false
theorem sharp_strict : ClassicalStatement false := strict_equiv.mpr Krzyz.krzyz
theorem sharp_closed : ClassicalStatement true := (port true).mpr
  (fun _ hn _ h => Krzyz.closed_bound hn h)

#print ClassicalStatement
#print Series
#print Class
#print Values
#print exampleFn
#print Krzyz.krzyz
#print axioms of_series
#print axioms of_holomorphic
#print axioms strict_equiv
#print axioms sharp_strict
#print axioms sharp_closed
#print axioms Krzyz.krzyz
#print axioms Krzyz.coefficient_maximum
#print axioms Krzyz.closed_bound
end Independent
