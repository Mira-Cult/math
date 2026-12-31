import PRAL2BridgeMathlib436.LiteralCodedInductionUniform
import OrdinalAnalysisAdaptersGoodsteinMathlib436.LiteralOmegaReflection
import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativeUniformMinimumTermination

/-! The original existential coded ACA0 omega-model sentence implies
the original arithmetic Goodstein termination sentence. We do not
infer ambient second-order well-ordering of arbitrary sets: induction
is on coded satisfaction within the single supplied model, and only
the final closed arithmetic conclusion is read back externally. -/
set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.Goodstein.Coded
open L2Logic.CodedOmega L2Logic.CodedOmega.Literal L2Logic.CodedOmega.Literal.L2Transfer
open L2Logic.Arithmetized L2Logic.L2 L2Logic.ACA0.Context PALogic.Spec.PA PALogic.PRRepresentation Aperture.Bridge
variable {T:L2Logic.L2.Form→Prop}{Γ:List L2Logic.L2.Form}

theorem codedModelUniformAlphabetMinimum {R S:Nat}(h:ModelClauses T Γ R S):
    D T Γ (satAt S (.num (formCode uniformAlphabetMinimum)) .zero .zero):=
  codedInductionUniform h (alphabetMinimum (.var 2)) 2 alphabetMinimumZeroSubstituted alphabetMinimumSuccessorSubstituted

theorem codedModelNativeGoodstein {R S:Nat}(h:ModelClauses T Γ R S):
    D T Γ (extraFormula nativeZeroFormula):=by
  let A:=uniformAlphabetMinimum
  let C:=extraFormula nativeZeroFormula
  let ts:Fin 0→Term:=Fin.elim0
  have min:=codedModelUniformAlphabetMinimum h
  have d:D T Γ ((satCode S (fixedL2Code A) .zero .zero).compile ts):=
    (satValue S (fixedL2Code A) .zero .zero ts (.num (formCode A)) .zero .zero
      (constantGraphLiteral _ ts) (eqRefl _) (eqRefl _)).mpr min
  have source:L2Logic.ACA0.Derives harmlessTheory (.imp A C):=nativeUniformMinimumImpliesTermination
  have imp:=literalComputedTheorem h (.imp A C) source .zero .zero ts
  have r:= (fixedL2ImpSat S A C .zero .zero ts).mp imp
  have c:=computedMP (instanceRules h) (fixedL2Code A) (fixedL2Code C) .zero .zero ts
    (fixedL2CodeValid A ts) (fixedL2CodeValid C ts) r d
  exact (fixedClosedArithmeticRead (instanceRules h) (totalityFormula nativeZeroFormula)
    nativeZeroFormulaClosed .zero .zero ts).mp c

theorem openOmegaInContext (d:D T Γ omegaSentence)(goal:L2Logic.L2.Form)
    (b:D T (Γ++[modelBody 0 1]) goal)
    (fr0:∀ f∈Γ,0∉f.freeSetVars)(fr1:∀ f∈Γ,1∉f.freeSetVars)
    (h0:0∉goal.freeSetVars)(h1:1∉goal.freeSetVars):D T Γ goal:=by
  have o:D T Γ omegaUnclosed:=peelCloseNumbers d
  apply ex1Elim o _ fr0 h0
  let Δ:=Γ++[.ex1 1 (modelBody 0 1)]
  have e:D T Δ (.ex1 1 (modelBody 0 1)):=hyp (by simp [Δ])
  apply ex1Elim e
  · exact weaken b (by
      intro f hf
      rcases List.mem_append.mp hf with hf|hf
      · exact List.mem_append_left _ (List.mem_append_left _ hf)
      · exact List.mem_append_right _ hf)
  · intro f hf
    rcases List.mem_append.mp hf with hf|hf
    · exact fr1 f hf
    · have q:f=.ex1 1 (modelBody 0 1):=by simpa using hf
      subst f
      simp [L2Logic.L2.Form.ex1,L2Logic.L2.Form.freeSetVars]
  · exact h1

theorem omegaImpliesNativeGoodstein : L2Logic.ACA0.Derives T
    (.imp omegaSentence (extraFormula nativeZeroFormula)):=by
  change D T [] (.imp omegaSentence (extraFormula nativeZeroFormula))
  apply introImp
  let Γ0:List L2Logic.L2.Form:=[omegaSentence]
  have d:D T Γ0 omegaSentence:=hyp (by simp [Γ0])
  apply openOmegaInContext d (extraFormula nativeZeroFormula)
  · let Δ:=Γ0++[modelBody 0 1]
    have model:D T Δ (modelBody 0 1):=hyp (by simp [Δ])
    exact codedModelNativeGoodstein (extractModelClauses model)
  · intro f h;have e:f=omegaSentence:=by simpa [Γ0] using h
    subst f;rw [omegaSentence_setClosed];simp
  · intro f h;have e:f=omegaSentence:=by simpa [Γ0] using h
    subst f;rw [omegaSentence_setClosed];simp
  · unfold extraFormula;rw [L2Logic.ofPA_freeSetVars_nil];simp
  · unfold extraFormula;rw [L2Logic.ofPA_freeSetVars_nil];simp

#print axioms codedModelUniformAlphabetMinimum
#print axioms codedModelNativeGoodstein
#print axioms omegaImpliesNativeGoodstein
end OrdinalProperties.Goodstein.Coded
