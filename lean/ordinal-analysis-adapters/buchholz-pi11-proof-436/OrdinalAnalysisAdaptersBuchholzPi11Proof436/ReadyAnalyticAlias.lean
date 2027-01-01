import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyOracleMember
import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyPackedBad
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open ParameterFreeReaders Aperture.Bridge
open _root_.ParameterFreeReaders.Buchholz.ID.ND (analyticName OracleReverseBank ReadyOracleReverseBank singletonOracle analyticMemberCompleteR analyticMemberSoundR analyticGood oracleTableRel relationOperator accessibilityOperatorAt useTwoR)
open _root_.ParameterFreeReaders.Buchholz.ID.ND.ReadyProof (D)
variable {B : Bank}
noncomputable def analyticAliasProofR (history : PR 2) (p : PR 3) (N n : Nat) (A : NamedTy)
    (ha : A.general) (hc : A.closedAt 0) (hn : n<N) (hNames : A.namesBelow n)
    (b : ReadyOracleReverseBank B history p (3+n) 1 (3+N) (aliasTemplate (codedRuntimeSymbols 2) N A)) :
    {d : AliasWitnessProof B (runtimeTruth history p) (codedRuntimeSymbols 2) (analyticNames N) n A // d.ready history p} := by
  let s:=codedRuntimeSymbols 2
  let F:=aliasTemplate s N A
  let W:=singletonOracle (3+n) ltSymbol b.rel (.var 0)
  have hnames : shiftPred ∘ analyticNames N=analyticNames N := namesParamEq _ (analyticNamesClosed N) _
  have hname : shiftPred (analyticNames N n)=analyticName (3+n) := by
    change (shiftPred ∘ analyticNames N) n=analyticName (3+n)
    rw [hnames]
    simp [analyticNames,hn]
  have hs : s.stepRow≠3+N := by change 2≠3+N; omega
  have hLow := aliasTemplateLower s N n A ha (show s.stepRow<3+n by change 2<3+n; omega) hn hNames
  have hUnary := aliasTemplateUnary s N A ha
  let completeR : ∀ ρ, _root_.ParameterFreeReaders.Buchholz.ID.ND.ReadyProof.D B history p [(read (shiftPred (analyticNames N n)) (.var 0)).neg]
      (structuredBad s A (shiftPred ∘ analyticNames N) (shiftPred ∘ ρ) (.var 0) (unpackWitness A W)) := by
    intro ρ
    rw [hname,hnames,unpackBadExact,aliasBadClosed s N A ha hc]
    rw [←aliasTemplateRoot s N A ha hs]
    exact analyticMemberCompleteR b hUnary (.var 0)
  -- Soundness is built from actual source witness packing and the proved
  -- forward exclusion, selecting only proofs with a literal readiness proof.
  let soundR := fun (ρ : Nat→Formula) (v : NTerm) (V : WitnessData) (Q : Formula)=> (show _root_.ParameterFreeReaders.Buchholz.ID.ND.ReadyProof.D B history p [read (shiftPred (analyticNames N n)) v,structuredBad s A (shiftPred ∘ analyticNames N) ρ v V] Q from by
    rw [hname,hnames]
    let W':=packWitness (normalizeWitness A V)
    let hd:=Classical.choice (structuredPackBadReady history p s A ha (analyticNames N) ρ v V (B:=B))
    rw [aliasBadClosed s N A ha hc,←aliasTemplateRoot s N A ha hs] at hd
    exact useTwoR (analyticMemberSoundR b.parity (3+n) (3+N)
      b.hLt b.hEq F W' hUnary hLow b.base.hB b.base.hi v Q)
      (_root_.ParameterFreeReaders.Buchholz.ID.ND.ReadyProof.hyp List.mem_cons_self)
      (_root_.ParameterFreeReaders.Buchholz.ID.ND.ReadyProof.useSequent [structuredBad s A (analyticNames N) ρ v V] hd (fun q h=>by
        have he:=List.mem_singleton.mp h; subst q
        exact _root_.ParameterFreeReaders.Buchholz.ID.ND.ReadyProof.hyp (List.mem_cons_of_mem _ List.mem_cons_self))))
  exact ⟨⟨unpackWitness A W,(fun ρ=>(completeR ρ).val),(fun ρ v V Q=>(soundR ρ v V Q).val)⟩,
    (fun ρ=>(completeR ρ).property),(fun ρ v V Q=>(soundR ρ v V Q).property)⟩
#print axioms analyticAliasProofR
end ParameterFreeReaders.Buchholz.ID.Candidates
