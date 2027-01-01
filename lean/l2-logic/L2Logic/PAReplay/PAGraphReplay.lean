import L2Logic.PAReplay.ProofSpecialization
import L2Logic.PRGraphTotality
import L2Logic.PRGraphFunctional

set_option warningAsError true
set_option maxHeartbeats 20000000
set_option maxRecDepth 10000

pa_replay L2Logic.ACA0.Context.totalZero
#check PAProofReplay.L2Logic.ACA0.Context.totalZero
#print axioms PAProofReplay.L2Logic.ACA0.Context.totalZero

pa_replay L2Logic.ACA0.Context.compileTotal
#check PAProofReplay.L2Logic.ACA0.Context.compileTotal
#print axioms PAProofReplay.L2Logic.ACA0.Context.compileTotal

pa_replay L2Logic.ACA0.Context.compileFunctionalImp
#print axioms PAProofReplay.L2Logic.ACA0.Context.compileFunctionalImp

namespace PALogic.PRRepresentation
open PALogic.Spec.PA Aperture.Bridge L2Logic.PAOnly L2Logic.L2

/-- All arities and every actual primitive-recursive description, in the
literal original PA Hilbert calculus (not ACA0 or a semantic surrogate). -/
theorem paGraphTotal {m : Nat} (p : PR m) (ts : Fin m→Term) (y : Nat)
    (fresh : ∀ i,y∉(ts i).vars) : PALogic.Spec.PA.Derives (.ex y (compile p ts (.var y))) := by
  have h := PAProofReplay.L2Logic.ACA0.Context.compileTotal (T:=fun _=>False) p ts y fresh
  change L2Logic.PAOnly.Derives (fun _=>False) (.ex0 y (ofPA (compile p ts (.var y)))) at h
  have e := h (fun _ h=>False.elim h)
  change PALogic.Spec.PA.Derives (.neg (.all y (.neg (erase (ofPA (compile p ts (.var y))))))) at e
  rw [eraseOfPA] at e
  exact e

theorem paGraphFunctional {m : Nat} (p : PR m) (ts : Fin m→Term) (a b : Term) :
    PALogic.Spec.PA.Derives (.imp (compile p ts a) (.imp (compile p ts b) (.eq a b))) := by
  have h := PAProofReplay.L2Logic.ACA0.Context.compileFunctionalImp (T:=fun _=>False) p ts a b
  have e := h (fun _ h=>False.elim h)
  change PALogic.Spec.PA.Derives (.imp (erase (ofPA (compile p ts a))) (.imp (erase (ofPA (compile p ts b))) (.eq a b))) at e
  rwa [eraseOfPA,eraseOfPA] at e

#print axioms paGraphTotal
#print axioms paGraphFunctional
end PALogic.PRRepresentation
