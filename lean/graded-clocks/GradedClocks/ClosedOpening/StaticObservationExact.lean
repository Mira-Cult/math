import GradedClocks.ClosedOpening.PhysicalAdequacy
import GradedClocks.ClosedOpening.BoardObservationRank
namespace Aperture.Graded.Port
open Aperture.Graded Aperture.Graded.Raw
open Aperture.Graded.ParametricRealize
set_option autoImplicit false
variable {n d p : Nat}

theorem staticSilent (root : Static n d (Plan.initial p)) (x : StaticCell n d)
    (k : List (StaticFrame n d)) (op : StaticFrame n d) (a : Nat)
    (h : ParametricRealize.visible op=false) :
    step (strategyRules root) x k a op=step (strategyRules root) x k 0 op := by
  cases op with
  | loop q=>cases q <;> rfl
  | _=>first | rfl | contradiction

/-- Exact query-tree readout, not merely a lower embedding, for the
single checked strategy. Every private action ignores the observer's
reply digit and is replayed on the actual board by strategyStep. -/
theorem staticObservationExact (root : Static n d (Plan.initial p)) {s : StaticState n d} {t : Tree Nat}
    (h : Shows (staticModeRuntime root).toRuntime s t) :
    ∃ hs : Stops (strategyRules root) s,
      branch ParametricRealize.visible s (accessible hs)=t := by
  induction h with
  | @done x =>
    refine ⟨.done _,?_⟩
    generalize accessible (Stops.done (R:=strategyRules root) x)=acc
    cases acc
    rfl
  | @privateStep x k op t hidden _ ih =>
    obtain ⟨h0,he⟩ := ih
    have all (a : Nat) : Stops (strategyRules root) (step (strategyRules root) x k a op) := by
      rw [staticSilent root x k op a hidden]
      exact h0
    refine ⟨.next all,?_⟩
    rw [unfoldBranch,hidden]
    exact he
  | @ask x k f u hs ih =>
    let all : ∀ a, Stops (strategyRules root) (step (strategyRules root) x k a (.ask f)) :=
      fun a=>Classical.choose (ih a)
    refine ⟨.next all,?_⟩
    rw [unfoldBranch]
    simp only [ParametricRealize.visible,ite_true]
    congr
    funext a
    exact Classical.choose_spec (ih a)

#print axioms staticObservationExact
end Aperture.Graded.Port
