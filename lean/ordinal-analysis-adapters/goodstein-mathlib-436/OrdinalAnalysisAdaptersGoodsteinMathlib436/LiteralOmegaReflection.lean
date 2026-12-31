import PRAL2BridgeMathlib436.LiteralClosedArithmetic
import OrdinalAnalysisAdaptersGoodsteinMathlib436.LiteralSourceReflection
import L2LogicMathlib436.ModelScope

/-! Literal source-reflection theorem in the omega-model extension of
the original ACA₀ calculus. A fixed closed extra arithmetic sentence
is retained exactly; satisfaction of it follows from its ambient
object-level derivation, not from a semantic truth hypothesis. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
namespace OrdinalProperties.Goodstein.Coded
open L2Logic.CodedOmega L2Logic.CodedOmega.Literal L2Logic.CodedOmega.Literal.L2Transfer
open L2Logic.Arithmetized L2Logic.L2 L2Logic.ACA0.Context PALogic.Spec.PA PALogic.PAControls PALogic.PRRepresentation Aperture.Bridge Aperture.Code LogicCommon.Hilbert
open Aperture.PRA
variable {T : L2Logic.L2.Form→Prop} {Γ : List L2Logic.L2.Form}

theorem closedExtraTruth {R S : Nat} (h:InstanceRules T Γ R S) (extra : PALogic.Spec.PA.Form)
    (closed:(ofPA extra).freeNumVars=[]) (proof:D T Γ (ofPA extra)) :
    ExtraTruth T Γ S (.num (formCode (ofPA extra))) := by
  intro a b
  let ts:=terms2 a b
  have d:= (fixedClosedArithmeticRead h extra closed (.proj 0) (.proj 1) ts).mpr proof
  exact (satValue S (fixedCode extra) (.proj 0) (.proj 1) ts (.num (formCode (ofPA extra))) a b
    (constGraph _ ts) (eqRefl _) (eqRefl _)).mp d

def reflectionFormula (extra : PALogic.Spec.PA.Form) (d : PR 3) : L2Logic.L2.Form :=
  .all0 0 (.all0 1 (.imp (graph (sourceVerifierLiteral extra d) (terms2 (.var 0) (.var 1)) (.num 1))
    (ambientTotality d (.var 0) 2 3)))

theorem omegaSourceReflection (omegaProof:L2Logic.ACA0.Derives T omegaSentence)
    (extra : PALogic.Spec.PA.Form) (d : PR 3) (closed:(extraFormula extra).freeNumVars=[])
    (extraProof:L2Logic.ACA0.Derives T (extraFormula extra)) :
    L2Logic.ACA0.Derives T (reflectionFormula extra d) := by
  apply openOmega omegaProof
  · let Δ := [modelBody 0 1]
    let P := graph (sourceVerifierLiteral extra d) (terms2 (.var 0) (.var 1)) (.num 1)
    unfold reflectionFormula
    apply gen0
    · apply gen0
      · apply introImp
        let Θ:=Δ++[P]
        have hm:D T Θ (modelBody 0 1):=hyp (by simp [Θ,Δ])
        let h:=extractModelClauses hm
        have he:D T Θ (extraFormula extra):=lift extraProof
        have et:ExtraTruth T Θ 1 (.num (formCode (extraFormula extra))) :=
          closedExtraTruth (instanceRules h) (totalityFormula extra) closed he
        exact sourceVerifierReflection h extra d (.var 0) (.var 1) et 2 3
          (by decide) (by decide) (by decide) (hyp (by simp [Θ,P]))
      · intro q hq
        simp only [List.mem_singleton] at hq
        rw [hq,modelBody_numClosed]
        exact List.not_mem_nil
    · intro q hq
      simp only [List.mem_singleton] at hq
      rw [hq,modelBody_numClosed]
      exact List.not_mem_nil
  · simp [reflectionFormula,ambientTotality,L2Logic.L2.Form.ex0,L2Logic.L2.Form.freeSetVars,L2Logic.ofPA_freeSetVars_nil,graph]
  · simp [reflectionFormula,ambientTotality,L2Logic.L2.Form.ex0,L2Logic.L2.Form.freeSetVars,L2Logic.ofPA_freeSetVars_nil,graph]

#print axioms closedExtraTruth
#print axioms omegaSourceReflection
end OrdinalProperties.Goodstein.Coded
