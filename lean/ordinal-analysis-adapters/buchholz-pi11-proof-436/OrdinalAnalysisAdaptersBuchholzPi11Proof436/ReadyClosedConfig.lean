import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyAlias
import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyNonlocalGen
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open Aperture.Bridge Aperture.PRA Aperture.PRA.Packed Aperture.KB ParameterFreeReaders Numeric
open scoped Aperture.PRA.Packed
variable {B : Bank}
theorem Closure.terminalWitnessed_ready (history : PR 2) (p : PR 3) (i : Nat) (A : NamedTy)
    (names ρ : Nat→Formula) (W : WitnessData)
    (hB : ConfigClosureRule B (runtimeTruth history p) i stepSymbol) (hi : i<B.operators.length)
    (hc : ClosureReady history p i hB) :
    PRAReady history p (Closure.terminalWitnessed history p i A names ρ W hB hi) := by
  unfold Closure.terminalWitnessed
  apply structuredGoodIntro_ready
  apply ND.orRight_ready
  apply ND.theoremIn_ready
  apply PRAReady.terminalDone
  exact hc
theorem initialEvalClause (history : PR 2) (p : PR 3) (t : ParameterFreeReaders.Term) :
    ClauseProof history p [.arith 11 [.num (termCode t),.num 0,.num (pack [0]),.num (configCode (.eval t [] .done))] true] := by
  apply clauseProofOfModel
  · simp [Formula.arithmeticLiteral]
  · intro M _ _ ν
    refine ⟨_,List.mem_cons_self,?_⟩
    rw [evalAtomModel,numeralTermM,numeralTermM,numeralTermM,numeralTermM]
    have e : configCode (.eval t [] .done)=pack [0,termCode t,0,pack [0]] := by simp only [configCode,envCode_nil,stackCode]
    rw [e,numeralPackM]
    rfl
theorem Closure.FixedWitnessedSource.config_ready (history : PR 2) (p : PR 3) (i : Nat)
    (hB : ConfigClosureRule B (runtimeTruth history p) i stepSymbol) (hi : i<B.operators.length)
    {t : ParameterFreeReaders.Term} {A : NamedTy} (names ρ : Nat→Formula)
    (d : FixedWitnessedSource B (runtimeTruth history p) (codedRuntimeSymbols i) names [] (termCode t) A)
    (hc : ClosureReady history p i hB) (hd : ∀ ρ e k W,PRAReady history p (d ρ e k W)) :
    PRAReady history p (Closure.FixedWitnessedSource.config history p i hB hi names ρ d) := by
  unfold Closure.FixedWitnessedSource.config
  apply ND.impElim_ready
  · apply ND.allElim_ready
    apply useSequent_ready
    · apply hd
    · intro a ha
      singleton_roster_eq
      apply Closure.terminalWitnessed_ready; exact hc
  · apply ND.theoremIn_ready
    change ∀ A∈_, ClauseProof history p A
    intro A hA
    simp only [StandardProof.atomicRoster,List.mem_singleton] at hA
    subst A
    exact initialEvalClause history p t
#print axioms Closure.FixedWitnessedSource.config_ready
end ParameterFreeReaders.Buchholz.ID.Candidates
