import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativePairFormula

set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.Context
open L2Logic.CodedOmega L2Logic.L2
open PALogic.Spec.PA PALogic.PRRepresentation PALogic.PAControls
open Aperture.Bridge
open Aperture.PRA.Object (pairProgram fiberTest)
open OrdinalProperties.Goodstein.Coded (v2)
variable {T:L2Logic.L2.Form→Prop}{Γ:List L2Logic.L2.Form}

theorem graphMemberFiber (f:PR 2)(n i u:Term)(X x z:Nat)
    (spec:D T Γ (fiberSpec f n X x))(fresh:x∉n.vars)
    (zi:z∉i.vars)(zu:z∉u.vars):
    D T Γ (graphMember X z i u)↔D T Γ (graph f (v2 n i) u):=by
  let B:=L2.Form.iff (.mem (.var x) X) (graph (fiberTest f) (v2 (.var x) n) (.num 1))
  let P:=L2.Form.and (pairFormula i u (.var z)) (.mem (.var z) X)
  have pf (w:Nat): P.subst0 z (.var w)=.and (pairFormula i u (.var w)) (.mem (.var w) X):=by
    simp [P,pairFormula,L2.Form.and,L2.Form.subst0,Term.subst,
      term_subst_of_not_mem i z (.var w) zi,term_subst_of_not_mem u z (.var w) zu]
  constructor
  · intro d
    change D T Γ (.ex0 z P) at d
    apply withExistsFreshShadow d (boundNums B)
    intro w _ hw _ _
    let Δ:=Γ++[P.subst0 z (.var w)]
    have ext:∀ q∈Γ,q∈Δ:=fun q h=>List.mem_append_left _ h
    have both:D T Δ (.and (pairFormula i u (.var w)) (.mem (.var w) X)):=pf w ▸ hyp (by simp [Δ])
    let ρ:Nat→Term:=fun k=>if k=0 then i else if k=1 then u else if k=2 then .var w else n
    have pa:D T Δ (pairFormula i u (.var w)):=mp ((under T Δ).and_left _ _) both
    have pr:D T Δ (graph pairProgram (v2 i u) (.var w)):=(pairFormulaGraph ρ).mp pa
    have mem:D T Δ (.mem (.var w) X):=mp ((under T Δ).and_right _ _) both
    have fc:=(fiberAtVar f n X x w (weaken spec ext) fresh hw).mp mem
    exact (fiberPairGraph f ρ pr).mpr fc
  · intro d
    change D T Γ (.ex0 z P)
    apply withGraphValue pairProgram (v2 i u) _ (boundNums B)
    intro w hw pr
    let Δ:=Γ++[graph pairProgram (v2 i u) (.var w)]
    have ext:∀ q∈Γ,q∈Δ:=fun q h=>List.mem_append_left _ h
    let ρ:Nat→Term:=fun k=>if k=0 then i else if k=1 then u else if k=2 then .var w else n
    have fc:=(fiberPairGraph f ρ pr).mp (weaken d ext)
    have mem:=(fiberAtVar f n X x w (weaken spec ext) fresh hw).mpr fc
    have pa:D T Δ (pairFormula i u (.var w)):=(pairFormulaGraph ρ).mpr pr
    have both:D T Δ (P.subst0 z (.var w)):= (pf w).symm ▸ (under T Δ).and_intro pa mem
    exact ex0Intro (safeVarOfNoBind z w P (by simp [P,pairFormula,L2.Form.and,boundNums])) both

#print axioms graphMemberFiber
end L2Logic.ACA0.Context
