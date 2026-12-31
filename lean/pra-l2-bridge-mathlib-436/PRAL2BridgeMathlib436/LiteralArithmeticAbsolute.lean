import PRAL2BridgeMathlib436.LiteralArithmeticAbsoluteCore
import PRAL2BridgeMathlib436.LiteralFixedTermGraph

/-! Full literal arithmetic readback to the original PA formula under
the numeric assignment, up to an explicit capture-safe alpha-renaming. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
namespace L2Logic.CodedOmega.Literal.L2Transfer
open L2Logic.L2 L2Logic.ACA0.Context L2Logic.Arithmetized PALogic.Spec.PA PALogic.PAControls PALogic.PRRepresentation Aperture.Bridge Aperture.Code LogicCommon.Hilbert
variable {T : L2.Form→Prop}

theorem arithmeticReadAlpha (p : PALogic.Spec.PA.Form) :
    ∀ {m : Nat} {Γ : List L2.Form} (a : PR m) (ts : Fin m→Term) (ρ : Nat→Term) (n : Nat),
    TermsBelow ts n→EnvBelow ρ n→ContextBelow Γ n→
    (∀ i,D T Γ (graph (lookupPR a (constant i)) ts (ρ i)))→
    (D T Γ ((arithmeticRead p a).compile ts) ↔ D T Γ (alphaEnv ρ (ofPA p) n)) :=
  arithmeticReadAlphaCore (fun a t ts ρ h=>fixedTermEvalGraph a t ts ρ h) p

theorem fixedArithmeticAbsolute {R S : Nat} {m : Nat} {Γ : List L2.Form}
    (h:InstanceRules T Γ R S) (p : PALogic.Spec.PA.Form) (a b : PR m) (ts : Fin m→Term)
    (ρ : Nat→Term) (n : Nat) (bt:TermsBelow ts n) (be:EnvBelow ρ n) (bc:ContextBelow Γ n)
    (look:∀ i,D T Γ (graph (lookupPR a (constant i)) ts (ρ i))) :
    D T Γ ((satCode S (fixedCode p) a b).compile ts) ↔ D T Γ (alphaEnv ρ (ofPA p) n) :=
  (fixedArithmeticRead p h a b ts).trans (arithmeticReadAlpha p a ts ρ n bt be bc look)

#print axioms arithmeticReadAlpha
#print axioms fixedArithmeticAbsolute
end L2Logic.CodedOmega.Literal.L2Transfer
