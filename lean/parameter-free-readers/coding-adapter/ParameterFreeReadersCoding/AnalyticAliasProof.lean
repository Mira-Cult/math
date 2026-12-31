import ParameterFreeReadersCoding.AnalyticAliasTemplate
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open ParameterFreeReaders Aperture.Bridge
open _root_.ParameterFreeReaders.Buchholz.ID.ND (analyticName OracleReverseBank singletonOracle analyticMemberComplete analyticMemberSound analyticGood oracleTableRel relationOperator accessibilityOperatorAt useTwo)
open _root_.ParameterFreeReaders.Buchholz.ID.Candidates.ND (Derives hyp)
variable {B : Bank}

/-- Exact general mixed-variance named declaration dictionary. All
formula witnesses are obtained by the actual finite analytic-tree
construction and ordinary row leastness. -/
noncomputable def analyticAliasProof (history : PR 2) (p : PR 3) (N n : Nat) (A : NamedTy)
    (ha : A.general) (hc : A.closedAt 0) (hn : n<N) (hNames : A.namesBelow n)
    (hB : B.operator (3+n)=relationOperator (3+n)
      (oracleTableRel (analyticGood ltSymbol eqSymbol (3+N) (aliasTemplate (codedRuntimeSymbols 2) N A))))
    (hi : 3+n<B.operators.length)
    (hNum : B.operator 1=accessibilityOperatorAt 1 ltSymbol) (hNumI : 1<B.operators.length) :
    AliasWitnessProof B (runtimeTruth history p) (codedRuntimeSymbols 2) (analyticNames N) n A := by
  let s:=codedRuntimeSymbols 2
  let F:=aliasTemplate s N A
  let b : OracleReverseBank B (runtimeTruth history p) (3+n) 1 ltSymbol eqSymbol (3+N) F :=
    ⟨runtimeParity _ _,truthLt _ _,truthEq _ _,hB,hi,hNum,hNumI⟩
  let W:=singletonOracle (3+n) ltSymbol b.rel (.var 0)
  have hnames : shiftPred ∘ analyticNames N=analyticNames N := namesParamEq _ (analyticNamesClosed N) _
  have hname : shiftPred (analyticNames N n)=analyticName (3+n) := by
    change (shiftPred ∘ analyticNames N) n=analyticName (3+n)
    rw [hnames]
    simp [analyticNames,hn]
  have hs : s.stepRow≠3+N := by change 2≠3+N; omega
  have hLow := aliasTemplateLower s N n A ha (show s.stepRow<3+n by change 2<3+n; omega) hn hNames
  have hUnary := aliasTemplateUnary s N A ha
  refine ⟨unpackWitness A W,?_,?_⟩
  · intro ρ
    rw [hname,hnames,unpackBadExact,aliasBadClosed s N A ha hc]
    rw [←aliasTemplateRoot s N A ha hs]
    exact analyticMemberComplete b hUnary (.var 0)
  · intro ρ v V Q
    rw [hname,hnames]
    let W':=packWitness (normalizeWitness A V)
    have hd := structuredPackBad history p s A ha (analyticNames N) ρ v V (B:=B)
    rw [aliasBadClosed s N A ha hc,←aliasTemplateRoot s N A ha hs] at hd
    exact useTwo (analyticMemberSound (runtimeParity _ _) (3+n) ltSymbol eqSymbol (3+N)
      (truthLt _ _) (truthEq _ _) F W' hUnary hLow hB hi v Q)
      (hyp List.mem_cons_self)
      (useSequent [structuredBad s A (analyticNames N) ρ v V] hd (fun q h=>by
        have he:=List.mem_singleton.mp h; subst q
        exact hyp (List.mem_cons_of_mem _ List.mem_cons_self)))

#print axioms analyticAliasProof
end ParameterFreeReaders.Buchholz.ID.Candidates
