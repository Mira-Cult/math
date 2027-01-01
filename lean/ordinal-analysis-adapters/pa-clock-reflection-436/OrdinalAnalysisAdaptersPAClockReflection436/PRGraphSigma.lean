import PAAnalysis.ProofTheory.Bounding
import PALogic.PRScope

/-! The existing PA primitive-recursive graph compiler already produces
the exact source `Sigma1Form` grammar used by the reflection checker. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
namespace PALogic.PRRepresentation
open Spec.PA Spec.TraceEncoding PATrace PAControls Aperture.Bridge BeeperPA.CutElim

theorem betaSigma (a b c d : Term) : Sigma1Form (betaForm a b c d) := by
  unfold betaForm
  exact .and (.lt _ _) (Sigma1Form.bEx _ _ (.eq _ _))

theorem quantifySigma (lo m : Nat) (p : Form) (hp : Sigma1Form p) :
    Sigma1Form (quantify lo m p) := by
  induction m generalizing lo with
  | zero => exact hp
  | succ m ih => exact .ex _ (ih (lo+1))

theorem compileSigma {n : Nat} (p : PR n) (ts : Fin n→Term) (out : Term) :
    Sigma1Form (compile p ts out) := by
  induction p generalizing out with
  | zero => exact .eq _ _
  | succ => exact .eq _ _
  | proj => exact .eq _ _
  | comp f args ih jh =>
    unfold compile compSyntax
    apply quantifySigma
    apply Sigma1Form.and
    · apply Sigma1Form.conjList
      intro x hx
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
      exact jh i _ _
    · exact ih _ _
  | recN b s ih jh =>
    unfold compile recSyntax
    apply Sigma1Form.ex
    apply Sigma1Form.ex
    apply Sigma1Form.and
    · exact .ex _ (.and (betaSigma ..) (ih _ _))
    · apply Sigma1Form.and
      · apply Sigma1Form.bAll
        · intro h
          have lt := boundArg ts out 0 _ h
          omega
        · exact .ex _ (.ex _ (.and (betaSigma ..) (.and (betaSigma ..) (jh _ _))))
      · exact .ex _ (.ex _ (.and (.eq _ _) (.and (betaSigma ..) (.eq _ _))))

#print axioms compileSigma
end PALogic.PRRepresentation
