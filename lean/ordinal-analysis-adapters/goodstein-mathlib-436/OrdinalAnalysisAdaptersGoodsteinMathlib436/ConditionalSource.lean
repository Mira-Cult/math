import PRALogic.ModelAutomation.ConditionalOrder
import OrdinalAnalysisAdaptersGoodsteinMathlib436.ParametricPRGraph

/-! Article 1's conditional comparison: a literal ACA0 derivation that
the underlying coded well-order implies absence of accepted proof codes.
The proof constructs the arithmetic graph n ↦ p+n inside the theory,
using the checked arbitrary-model PRA matrix. -/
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

def conditionalAccepted (p : PR 1) (a : Term) := graph p (fun _=>a) (.num 1)
def conditionalDomain : L2.Form := .eq .zero .zero
def conditionalCompare (p : PR 1) := graph (lessProgram p) (v2 (.var 2) (.var 1)) (.num 1)
def conditionalWO (p : PR 1) := wellOrderFormula conditionalDomain (conditionalCompare p)

theorem sourceAcceptedGraphStep (p : PR 1) (f r : PR 2)
    (der : Aperture.PRA.Object.Derives Aperture.PRA.Object.plain []
      (.imp (Object.accepted p (.var 0))
        (.imp (.eq (Tm.two f (.var 0) (.var 1)) (.var 2))
          (.imp (.eq (Tm.two f (.var 0) (.succ (.var 1))) (.var 3))
            (.eq (Tm.two r (.var 3) (.var 2)) (.succ .zero))))))
    (ρ : Nat→Term)
    (ok : D T Γ (conditionalAccepted p (ρ 0)))
    (a : D T Γ (graph f (v2 (ρ 0) (ρ 1)) (ρ 2)))
    (b : D T Γ (graph f (v2 (ρ 0) (.succ (ρ 1))) (ρ 3))) :
    D T Γ (graph r (v2 (ρ 3) (ρ 2)) (.num 1)) := by
  have v (i:Nat):D T Γ (termGraph (.var i) ρ (ρ i)):=(termVar i ρ (ρ i) Γ).mpr (eqRefl _)
  have succ : D T Γ (termGraph (.succ (.var 1)) ρ (.succ (ρ 1))) := termSuccGraph ρ (.var 1) (ρ 1) (v 1)
  have one : D T Γ (termGraph (.succ .zero) ρ (.num 1)) := termSuccGraph ρ .zero .zero (termZeroGraph _)
  have o : D T Γ (translate ρ (Object.accepted p (.var 0))) := by
    apply (translateOpEqValues p (fun _=>.var 0) (.succ .zero) ρ (fun _=>ρ 0) (.num 1)
      (fun _=>v 0) one).mpr
    exact ok
  have h := praLiteralTransfer (T:=T) der ρ
  change D T [] (.imp (translate ρ (Object.accepted p (.var 0)))
    (.imp (translate ρ (.eq (Tm.two f (.var 0) (.var 1)) (.var 2)))
      (.imp (translate ρ (.eq (Tm.two f (.var 0) (.succ (.var 1))) (.var 3)))
        (translate ρ (.eq (Tm.two r (.var 3) (.var 2)) (.succ .zero)))))) at h
  let ar := twoEqRead (T:=T) (Γ:=Γ) f (.var 0) (.var 1) (.var 2) ρ _ _ _ (v 0) (v 1) (v 2)
  let br := twoEqRead (T:=T) (Γ:=Γ) f (.var 0) (.succ (.var 1)) (.var 3) ρ _ _ _ (v 0) succ (v 3)
  let rr := twoEqRead (T:=T) (Γ:=Γ) r (.var 3) (.var 2) (.succ .zero) ρ _ _ _ (v 3) (v 2) one
  exact rr.mp (mp (mp (mp (weaken h (by simp)) o) (ar.mpr a)) (br.mpr b))

theorem conditionalSourceStep (p : PR 1) (ρ : Nat→Term)
    (ok : D T Γ (conditionalAccepted p (ρ 0)))
    (a : D T Γ (graph plus (v2 (ρ 0) (ρ 1)) (ρ 2)))
    (b : D T Γ (graph plus (v2 (ρ 0) (.succ (ρ 1))) (ρ 3))) :
    D T Γ (graph (lessProgram p) (v2 (ρ 3) (ρ 2)) (.num 1)) :=
  sourceAcceptedGraphStep p plus (lessProgram p) (Object.literalGraphDescent p) ρ ok a b

private theorem conditionalWOFresh (p : PR 1) (x : Nat) (hx : x≤2) :
    x∉(conditionalWO p).freeNumVars := by
  have cases : x=0∨x=1∨x=2 := by omega
  rcases cases with rfl|rfl|rfl <;>
    simp [conditionalWO,wellOrderFormula,badGraph,totalGraph,singleGraph,legalGraph,descendingGraph,
      conditionalDomain,L2.Form.and,L2.Form.ex0,L2.Form.freeNumVars,g,gNext,graphMember,pairFormula,Term.vars,List.mem_filter]

private theorem conditionalWOParameterFresh (p : PR 1) :
    4∉(conditionalWO p).freeNumVars := by
  have hc : 4∉(conditionalCompare p).freeNumVars :=
    graphFreshNumber _ _ _ 4
      (fun i=>Fin.cases (by decide) (fun j=>Fin.cases (by decide) (fun k=>Fin.elim0 k) j) i) (by decide)
  simp [conditionalWO,wellOrderFormula,badGraph,totalGraph,singleGraph,legalGraph,descendingGraph,
    conditionalDomain,L2.Form.and,L2.Form.ex0,L2.Form.freeNumVars,g,gNext,graphMember,pairFormula,Term.vars,List.mem_filter,hc]

private theorem acceptedFresh (p : PR 1) (x : Nat) (h : x≠4) :
    x∉(conditionalAccepted p (.var 4)).freeNumVars :=
  graphFreshNumber _ _ _ x (fun _=>by simp [Term.vars,h]) (by simp [Term.num,Term.vars])

theorem conditionalWOExcludesProof (p : PR 1) :
    D T [] (.imp (conditionalWO p) (.all0 4 (.neg (conditionalAccepted p (.var 4))))) := by
  apply introImp
  apply gen0
  · let Γ := [conditionalWO p,conditionalAccepted p (.var 4)]
    have contra : D T Γ L2.Form.bot := by
      have wo : D T Γ (wellOrderFormula conditionalDomain (conditionalCompare p)) := hyp (by simp [Γ,conditionalWO])
      apply paramGraphContradiction (T:=T) (Γ:=Γ) plus conditionalDomain (conditionalCompare p) wo
      · intro x hx q hq
        simp [Γ] at hq
        rcases hq with rfl|rfl
        · exact conditionalWOFresh p x hx
        · exact acceptedFresh p x (by omega)
      · intro q hq
        simp [Γ] at hq
        rcases hq with rfl|rfl
        · change 0∉(L2.Form.all1 0 (.neg (badGraph conditionalDomain (conditionalCompare p)))).freeSetVars
          simp [L2.Form.freeSetVars,List.mem_filter]
        · exact graphFreshSet _ _ _ _
      · intro Δ _ _
        exact eqRefl _
      · intro Δ ext a b
        let ρ : Nat→Term := fun k=>if k=0 then .var 4 else if k=1 then .var 0 else if k=2 then .var 1 else .var 2
        have ok : D T Δ (conditionalAccepted p (ρ 0)) := hyp (ext _ (by simp [Γ,ρ]))
        exact conditionalSourceStep p ρ ok a b
    have imp : D T [conditionalWO p] (.imp (conditionalAccepted p (.var 4)) L2.Form.bot) := introImp contra
    apply (under T [conditionalWO p]).mp ((under T [conditionalWO p]).contrapos imp)
    exact (under T [conditionalWO p]).mp ((under T [conditionalWO p]).dni _) (eqRefl .zero)
  · intro q h
    have e:q=conditionalWO p:=by simpa using h
    subst q
    exact conditionalWOParameterFresh p

#print axioms conditionalSourceStep
#print axioms conditionalWOExcludesProof
end L2Logic.ACA0.Context
