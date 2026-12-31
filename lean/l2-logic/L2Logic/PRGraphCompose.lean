import L2Logic.PRGraphCoherence
import ArithmeticCoding.PrimitiveOps

/-! Relational substitution of primitive-recursive argument programs:
fuse the syntax only through input composition, keeping recursion heads
intact. These are original PA graph derivation equivalences. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.Context
open L2Logic.L2 PALogic.Spec.PA PALogic.PRRepresentation Aperture.Bridge Aperture.Code
variable {T : L2.Form→Prop} {Γ : List L2.Form}

theorem graphCompValues {m k : Nat} (f : PR k) (gs : Fin k→PR m) (ts : Fin m→Term)
    (zs : Fin k→Term) (out : Term) (ds : ∀ i,D T Γ (graph (gs i) ts (zs i))) :
    D T Γ (graph (.comp f gs) ts out) ↔ D T Γ (graph f zs out) := by
  constructor
  · intro d
    apply withComposition f gs ts out d _ []
    intro lo ws _ _ es result
    have eqs i := compileFunctional (gs i) _ ts (ws i) (zs i) (es i) (weaken (ds i) (fun q h=>List.mem_append_left _ h))
    exact graphEqArgs f ws zs out eqs result
  · exact graphCompIntro f gs ts zs out ds

def composeInputs {m k : Nat} (f : PR k) (gs : Fin k→PR m) : PR m :=
  match f with
  | .zero=>.zero
  | .proj i=>gs i
  | .succ=>.comp .succ gs
  | .comp f hs=>.comp f (fun i=>composeInputs (hs i) gs)
  | .recN b s=>.comp (.recN b s) gs

theorem graphComposeInputs {m k : Nat} (f : PR k) (gs : Fin k→PR m) (ts : Fin m→Term)
    (zs : Fin k→Term) (out : Term) (ds : ∀ i,D T Γ (graph (gs i) ts (zs i))) :
    D T Γ (graph (composeInputs f gs) ts out) ↔ D T Γ (graph f zs out) := by
  induction f generalizing Γ out with
  | zero => rfl
  | proj i =>
    change D T Γ (graph (gs i) ts out) ↔ D T Γ (.eq (zs i) out)
    exact ⟨fun d=>compileFunctional (gs i) Γ ts (zs i) out (ds i) d,
      fun e=>graphEqOutput (gs i) ts e (ds i)⟩
  | succ => exact graphCompValues .succ gs ts zs out ds
  | recN b s ih jh => exact graphCompValues (.recN b s) gs ts zs out ds
  | comp f hs ih jh =>
    constructor
    · intro d
      apply withComposition f (fun i=>composeInputs (hs i) gs) ts out d _ []
      intro lo ws _ _ es result
      exact graphCompIntro f hs zs ws out
        (fun i=>(jh i gs zs (ws i) (fun j=>weaken (ds j) (fun q h=>List.mem_append_left _ h))).mp (es i)) result
    · intro d
      apply withComposition f hs zs out d _ []
      intro lo ws _ _ es result
      exact graphCompIntro f (fun i=>composeInputs (hs i) gs) ts ws out
        (fun i=>(jh i gs zs (ws i) (fun j=>weaken (ds j) (fun q h=>List.mem_append_left _ h))).mpr (es i)) result

#print axioms graphComposeInputs
end L2Logic.ACA0.Context
