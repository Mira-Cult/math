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

/-- Uniform typed-term transport to one accepted physical strategy.
This simultaneously gives exact selected query readout and inclusion
in the actual all-choice board. All static compiler front ends use
this same theorem. -/
theorem physicalObservationExact {m : Pure.T}
    (D : Tier.Deriv [] m .ground) (hc : (Tier.Factor.factor D).color≤0)
    (width : 3*Tier.Scan.height D+6≤d)
    (root : Static n d (Plan.initial p))
    (matchP : root.mode=modeErase id 0 (Tier.Factor.factor D) hc)
    {t : Tree Nat} (obs : Pure.Sees m t) :
    ∃ hs : Stops (strategyRules root) start,
      branch ParametricRealize.visible start (accessible hs)=t ∧
      BoardShows n d start t := by
  have h : (staticModeRuntime root).fitsMode ((staticModeRuntime root).root 0)
      (modeErase id 0 (Tier.Factor.factor D) hc) 1 := ⟨rfl,matchP⟩
  have h := ParametricLive.realizes D width (staticModeRuntime root) hc h obs
  obtain ⟨hs,hTree⟩ := staticObservationExact root h
  exact ⟨hs,hTree,actualFromStatic root h⟩

#print axioms staticObservationExact
#print axioms physicalObservationExact
end Aperture.Graded.Port
