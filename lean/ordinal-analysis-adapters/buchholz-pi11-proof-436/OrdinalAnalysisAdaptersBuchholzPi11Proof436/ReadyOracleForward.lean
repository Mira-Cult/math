import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyUnaryRootTruth
import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyOracleAnalyticTotal
import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyOracleNonmemberR
import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyOracleGoodIntroR
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
namespace ParameterFreeReaders.Buchholz.ID.ND
open Candidates Aperture.Bridge PRSource
variable {B : Bank} {history : PR 2} {op : PR 3}
noncomputable def analyticNonmemberR (parity : GraphParity (runtimeTruth history op)) (i oracle : Nat)
    (hLt : ∀ x y,runtimeTruth history op ltSymbol [x,y]=true ↔ x<y) (hEq : ∀ x y,runtimeTruth history op eqSymbol [x,y]=true ↔ x=y)
    (W F H : Formula) (hLow : oracleLower i oracle F)
    (hB : B.operator i=relationOperator i (oracleTableRel (analyticGood ltSymbol eqSymbol oracle F)))
    (hi : i<B.operators.length) (root u : NTerm) (ρ : Nat→NTerm)
    (hT : ReadyRootTruth B history op oracle W F H root ρ) :
    ReadyProof.D B history op [H,graphAtom pathSingletonPR [root] u] (.row i u false) := by
  apply oraclePrefixNonmemberR history op parity i _ (analyticEntryTemplate eqSymbol oracle W F) H
    (oracleGoodScope _ _ _) (analyticGoodLower i ltSymbol eqSymbol oracle F hLow) hB hi hLt hEq
    (fun k ρ=>Classical.choice (analyticEntryTotalProofReady history op parity oracle hEq W F k ρ)) root u ρ
  intro σ u
  exact oracleGoodFromPrefixR history op parity _ hLt hEq _ (H.subst σ) (root.subst σ) u _
    (fun c hc=>clauseCorrectSubstR history op _ H root ρ c
      (analyticClauseCorrectR parity oracle hLt hEq W F H root ρ hT c hc) σ)
noncomputable def unaryRootNonmemberR (parity : GraphParity (runtimeTruth history op)) (i oracle : Nat)
    (hLt : ∀ x y,runtimeTruth history op ltSymbol [x,y]=true ↔ x<y) (hEq : ∀ x y,runtimeTruth history op eqSymbol [x,y]=true ↔ x=y)
    (F W : Formula) (hF : ∀ n∈F.free,n=0) (hLow : oracleLower i oracle F)
    (hB : B.operator i=relationOperator i (oracleTableRel (analyticGood ltSymbol eqSymbol oracle F)))
    (hi : i<B.operators.length) (v r : NTerm) :
    ReadyProof.D B history op [unaryRoot F oracle W v,graphAtom pathSingletonPR [v] r] (.row i r false) :=
  analyticNonmemberR parity i oracle hLt hEq W F _ hLow hB hi v r NTerm.var
    (unaryRootTruthR parity oracle hEq F W hF v)
#print axioms unaryRootNonmemberR
end ParameterFreeReaders.Buchholz.ID.ND
