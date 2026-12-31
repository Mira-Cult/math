import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativePRGraphFiber

set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.Context
open L2Logic.L2 PALogic.Spec.PA PALogic.PRRepresentation Aperture.Bridge

/-- Freshness of the actual compiled PR graph depends only on its
external argument and output terms, not on the size of the program. -/
theorem graphFreshNumber {k:Nat}(f:PR k)(ts:Fin k→Term)(out:Term)(x:Nat)
    (ht:∀ i,x∉(ts i).vars)(ho:x∉out.vars):
    x∉(graph f ts out).freeNumVars:=by
  intro h
  unfold graph at h
  rw [L2Logic.ofPA_freeNumVars] at h
  rcases compile_scope f ts out x h with h|⟨i,hi⟩
  · exact ho h
  · exact ht i hi

theorem graphFreshSet {k:Nat}(f:PR k)(ts:Fin k→Term)(out:Term)(X:Nat):
    X∉(graph f ts out).freeSetVars:=by
  unfold graph;rw [L2Logic.ofPA_freeSetVars_nil];simp

#print axioms graphFreshNumber
end L2Logic.ACA0.Context
