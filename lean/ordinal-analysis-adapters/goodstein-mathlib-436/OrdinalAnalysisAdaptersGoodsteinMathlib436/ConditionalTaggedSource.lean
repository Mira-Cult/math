import PRALogic.ModelAutomation.ConditionalTaggedModel
import OrdinalAnalysisAdaptersGoodsteinMathlib436.ConditionalSource

/-! Literal right-cut exclusion for the same parity-tagged conditional
order. Variable 5 names an arbitrary right-hand point. The theorem
does not require that point to be valid, so in particular applies
to every actual right-hand cut. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
namespace L2Logic.ACA0.Context
open L2Logic.L2 L2Logic.CodedOmega
open PALogic.Spec.PA PALogic.PRRepresentation PALogic.PAControls
open Aperture.Bridge Aperture.Code
open Aperture.PRA.Packed.ConditionalOrder
open Aperture.PRA.Object (Tm Fm)
open OrdinalProperties.Goodstein.Coded (v2 twoEqRead)
variable {T : L2Logic.L2.Form→Prop} {Γ : List L2Logic.L2.Form}

def taggedCutDomain (p dom : PR 1) (r : PR 2) :=
  graph (tagRightCut dom (lessProgram p) r) (v2 (.var 1) (.var 5)) (.num 1)
def taggedCutCompare (p : PR 1) (r : PR 2) :=
  graph (tagLess (lessProgram p) r) (v2 (.var 2) (.var 1)) (.num 1)
def taggedCutWO (p dom : PR 1) (r : PR 2) :=
  wellOrderFormula (taggedCutDomain p dom r) (taggedCutCompare p r)

theorem taggedSourceStep (p : PR 1) (r : PR 2) (ρ : Nat→Term)
    (ok : D T Γ (conditionalAccepted p (ρ 0)))
    (a : D T Γ (graph doubledSum (v2 (ρ 0) (ρ 1)) (ρ 2)))
    (b : D T Γ (graph doubledSum (v2 (ρ 0) (.succ (ρ 1))) (ρ 3))) :
    D T Γ (graph (tagLess (lessProgram p) r) (v2 (ρ 3) (ρ 2)) (.num 1)) :=
  sourceAcceptedGraphStep p doubledSum (tagLess (lessProgram p) r)
    (Object.literalTaggedGraphDescent p r) ρ ok a b

theorem taggedSourceDomain (p dom : PR 1) (r : PR 2) (ρ : Nat→Term)
    (a : D T Γ (graph doubledSum (v2 (ρ 0) (ρ 1)) (ρ 2))) :
    D T Γ (graph (tagRightCut dom (lessProgram p) r) (v2 (ρ 2) (ρ 3)) (.num 1)) := by
  have v (i:Nat):D T Γ (termGraph (.var i) ρ (ρ i)):=(termVar i ρ (ρ i) Γ).mpr (eqRefl _)
  have one : D T Γ (termGraph (.succ .zero) ρ (.num 1)) := termSuccGraph ρ .zero .zero (termZeroGraph _)
  have h := praLiteralTransfer (T:=T) (Object.literalTaggedDomain p dom r) ρ
  change D T [] (.imp (translate ρ (.eq (Tm.two doubledSum (.var 0) (.var 1)) (.var 2)))
    (translate ρ (.eq (Tm.two (tagRightCut dom (lessProgram p) r) (.var 2) (.var 3)) (.succ .zero)))) at h
  let ar := twoEqRead (T:=T) (Γ:=Γ) doubledSum (.var 0) (.var 1) (.var 2) ρ _ _ _ (v 0) (v 1) (v 2)
  let rr := twoEqRead (T:=T) (Γ:=Γ) (tagRightCut dom (lessProgram p) r) (.var 2) (.var 3) (.succ .zero) ρ _ _ _ (v 2) (v 3) one
  exact rr.mp (mp (weaken h (by simp)) (ar.mpr a))

private theorem domFresh (p dom : PR 1) (r : PR 2) (x : Nat) (h1 : x≠1) (h5 : x≠5) :
    x∉(taggedCutDomain p dom r).freeNumVars :=
  graphFreshNumber _ _ _ x
    (fun i=>Fin.cases (by simp [Term.vars,h1]) (fun j=>Fin.cases (by simp [Term.vars,h5]) (fun k=>Fin.elim0 k) j) i)
    (by simp [Term.num,Term.vars])

private theorem taggedWOFresh (p dom : PR 1) (r : PR 2) (x : Nat) (hx : x≤2) :
    x∉(taggedCutWO p dom r).freeNumVars := by
  have cases : x=0∨x=1∨x=2 := by omega
  rcases cases with rfl|rfl|rfl <;>
    simp [taggedCutWO,wellOrderFormula,badGraph,totalGraph,singleGraph,legalGraph,descendingGraph,
      L2.Form.and,L2.Form.ex0,L2.Form.freeNumVars,g,gNext,graphMember,pairFormula,Term.vars,List.mem_filter,
      domFresh p dom r 2 (by decide) (by decide)]

private theorem taggedWOParameterFresh (p dom : PR 1) (r : PR 2) :
    4∉(taggedCutWO p dom r).freeNumVars := by
  have hc : 4∉(taggedCutCompare p r).freeNumVars :=
    graphFreshNumber _ _ _ 4
      (fun i=>Fin.cases (by decide) (fun j=>Fin.cases (by decide) (fun k=>Fin.elim0 k) j) i) (by decide)
  simp [taggedCutWO,wellOrderFormula,badGraph,totalGraph,singleGraph,legalGraph,descendingGraph,
    L2.Form.and,L2.Form.ex0,L2.Form.freeNumVars,g,gNext,graphMember,pairFormula,Term.vars,List.mem_filter,hc,
    domFresh p dom r 4 (by decide) (by decide)]

theorem taggedRightCutExcludesProof (p dom : PR 1) (r : PR 2) :
    D T [] (.imp (taggedCutWO p dom r) (.all0 4 (.neg (conditionalAccepted p (.var 4))))) := by
  apply introImp
  apply gen0
  · let Γ := [taggedCutWO p dom r,conditionalAccepted p (.var 4)]
    have contra : D T Γ L2.Form.bot := by
      have wo : D T Γ (wellOrderFormula (taggedCutDomain p dom r) (taggedCutCompare p r)) :=
        hyp (by simp [Γ,taggedCutWO])
      apply paramGraphContradiction (T:=T) (Γ:=Γ) doubledSum (taggedCutDomain p dom r) (taggedCutCompare p r) wo
      · intro x hx q hq
        simp [Γ] at hq
        rcases hq with rfl|rfl
        · exact taggedWOFresh p dom r x hx
        · exact graphFreshNumber _ _ _ x (fun _=>by simp [Term.vars,show x≠4 by omega]) (by simp [Term.num,Term.vars])
      · intro q hq
        simp [Γ] at hq
        rcases hq with rfl|rfl
        · change 0∉(L2.Form.all1 0 (.neg (badGraph (taggedCutDomain p dom r) (taggedCutCompare p r)))).freeSetVars
          simp [L2.Form.freeSetVars,List.mem_filter]
        · exact graphFreshSet _ _ _ _
      · intro Δ _ a
        let ρ : Nat→Term := fun k=>if k=0 then .var 4 else if k=1 then .var 0 else if k=2 then .var 1 else .var 5
        exact taggedSourceDomain p dom r ρ a
      · intro Δ ext a b
        let ρ : Nat→Term := fun k=>if k=0 then .var 4 else if k=1 then .var 0 else if k=2 then .var 1 else .var 2
        have ok : D T Δ (conditionalAccepted p (ρ 0)) := hyp (ext _ (by simp [Γ,ρ]))
        exact taggedSourceStep p r ρ ok a b
    have imp : D T [taggedCutWO p dom r] (.imp (conditionalAccepted p (.var 4)) L2.Form.bot) := introImp contra
    apply (under T [taggedCutWO p dom r]).mp ((under T [taggedCutWO p dom r]).contrapos imp)
    exact (under T [taggedCutWO p dom r]).mp ((under T [taggedCutWO p dom r]).dni _) (eqRefl .zero)
  · intro q h
    have e:q=taggedCutWO p dom r:=by simpa using h
    subst q
    exact taggedWOParameterFresh p dom r

#print axioms taggedSourceStep
#print axioms taggedSourceDomain
#print axioms taggedRightCutExcludesProof
end L2Logic.ACA0.Context
