import OrdinalAnalysisAdaptersGoodsteinMathlib436.LiteralDynamicReadback

/-! Literal numerical source reflection for the original actual
ACA₀+extra raw certificate verifier and totality formula compiler. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
namespace OrdinalProperties.Goodstein.Coded
open L2Logic.CodedOmega L2Logic.CodedOmega.Literal L2Logic.CodedOmega.Literal.L2Transfer
open L2Logic.Arithmetized L2Logic.L2 L2Logic.ACA0.Context PALogic.Spec.PA PALogic.PAControls PALogic.PRRepresentation Aperture.Bridge Aperture.Code LogicCommon.Hilbert
variable {T : L2Logic.L2.Form→Prop} {Γ : List L2Logic.L2.Form}

theorem constGraph {m : Nat} (c : Nat) (ts : Fin m→Term) : D T Γ (graph (constant c) ts (.num c)) := by
  induction c with
  | zero=>exact eqRefl _
  | succ c ih=>
    exact graphCompIntro .succ (fun _=>constant c) ts (fun _=>.num c) (.num (c+1)) (fun _=>ih) (eqRefl _)

theorem sourceVerifierArithmeticReflection {R S : Nat} (h:ModelClauses T Γ R S)
    (extra : PALogic.Spec.PA.Form) (d : PR 3) (e n : Term)
    (et:ExtraTruth T Γ S (.num (formCode (extraFormula extra))))
    (ok:D T Γ (graph (sourceVerifierLiteral extra d) (terms2 e n) (.num 1))) :
    D T Γ ((arithmeticRead (totalityTemplate d) parameterAssignment).compile (fun _=>e)) := by
  apply (printedTotalityArithmeticRead (instanceRules h) d e).mp
  let ts:=terms2 e n
  let gs:=verifierArgs extra d
  let extraCode:=Term.num (formCode (extraFormula extra))
  apply withGraphValue (gs 2) ts _ []
  intro q _ dq
  let Δ:=Γ++[graph (gs 2) ts (.var q)]
  have E:∀ f∈Γ,f∈Δ:=fun f hf=>List.mem_append_left _ hf
  let zs:=terms3 extraCode n (.var q)
  have ds:∀ i,D T Δ (graph (gs i) ts (zs i)):=by
    intro i
    refine Fin.cases (motive:=fun i=>D T Δ (graph (gs i) ts (zs i))) (constGraph _ ts)
      (fun j=>Fin.cases (eqRefl n) (fun k=>Fin.cases dq (fun z=>Fin.elim0 z) k) j) i
  have check:D T Δ (graph checkRawLiteral zs (.num 1)):=
    (graphCompValues checkRawLiteral gs ts zs (.num 1) ds).mp (weaken ok E)
  have sat:D T Δ (satAt S (.var q) .zero .zero):=
    certificateSound (ModelClauses.weaken' h E) extraCode n (.var q) .zero .zero (fun a b=>weaken (et a b) E) check
  have code:D T Δ (graph (totalityPrinter d) (fun _=>e) (.var q)):=
    (graphCompValues (totalityPrinter d) (fun _=>.proj 0) ts (fun _=>e) (.var q) (fun _=>eqRefl _)).mp dq
  exact (satValue S (totalityPrinter d) .zero .zero (fun _=>e) (.var q) .zero .zero code (eqRefl _) (eqRefl _)).mpr sat

#print axioms sourceVerifierArithmeticReflection
end OrdinalProperties.Goodstein.Coded
