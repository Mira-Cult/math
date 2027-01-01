import PRAL2BridgeMathlib436.Trajectory.LeastTransition
import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativePairFormula

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000
namespace L2Logic.Arithmetized.Trajectory
open L2Logic.L2 L2Logic.ACA0.Context L2Logic.CodedOmega L2Logic.Arithmetized L2Logic.Arithmetized.Relation
open PALogic.Spec.PA PALogic.PAControls PALogic.PRRepresentation Aperture.Bridge
variable {T:L2Logic.L2.Form→Prop}{Γ:List L2.Form}

theorem codedGraphRead (X z:Nat)(i a:Term)(zi:z∉i.vars)(za:z∉a.vars):
    D T Γ (graphMember X z i a) ↔ D T Γ ((graphRow X).compile (v2 i a)) := by
  let P:=L2.Form.and (pairFormula i a (.var z)) (.mem (.var z) X)
  have pf (w:Nat):P.subst0 z (.var w)=.and (pairFormula i a (.var w)) (.mem (.var w) X):=by
    simp [P,pairFormula,L2.Form.and,L2.Form.subst0,Term.subst,
      term_subst_of_not_mem i z (.var w) zi,term_subst_of_not_mem a z (.var w) za]
  constructor
  · intro d
    change D T Γ (.ex0 z P) at d
    apply withExistsFreshShadow d []
    intro w _ _ _ _
    let Δ:=Γ++[P.subst0 z (.var w)]
    have both:D T Δ (.and (pairFormula i a (.var w)) (.mem (.var w) X)):=pf w ▸ hyp (by simp [Δ])
    let ρ:Nat→Term:=fun k=>if k=0 then i else if k=1 then a else .var w
    have pa:D T Δ (pairFormula i a (.var w)):=mp ((under T Δ).and_left _ _) both
    have pr:D T Δ (graph pairPR (v2 i a) (.var w)):=(pairFormulaGraph ρ).mp pa
    have mem:D T Δ (.mem (.var w) X):=mp ((under T Δ).and_right _ _) both
    exact (memCompileValue pairPR (v2 i a) X (.var w) pr).mpr mem
  · intro d
    change D T Γ (.ex0 z P)
    apply withGraphValue pairPR (v2 i a) _ []
    intro w _ pr
    let Δ:=Γ++[graph pairPR (v2 i a) (.var w)]
    have ext:∀ f∈Γ,f∈Δ:=fun f hf=>List.mem_append_left _ hf
    let ρ:Nat→Term:=fun k=>if k=0 then i else if k=1 then a else .var w
    have mem:=(memCompileValue pairPR (v2 i a) X (.var w) pr).mp (weaken d ext)
    have pa:D T Δ (pairFormula i a (.var w)):=(pairFormulaGraph ρ).mpr pr
    have both:D T Δ (P.subst0 z (.var w)):=(pf w).symm ▸ (under T Δ).and_intro pa mem
    exact ex0Intro (safeVarOfNoBind z w P (by simp [P,pairFormula,L2.Form.and,boundNums])) both

#print axioms codedGraphRead
end L2Logic.Arithmetized.Trajectory
