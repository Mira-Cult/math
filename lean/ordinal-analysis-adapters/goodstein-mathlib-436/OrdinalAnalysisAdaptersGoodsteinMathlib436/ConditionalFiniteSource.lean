import L2Logic.CodedNatDescent
import PRAL2Bridge.PredicateOrderTransfer
import PALogic.PRNumeralProof
import OrdinalAnalysisAdaptersGoodsteinMathlib436.ConditionalTaggedSource

/-! Positive finite cuts of the literal conditional tagged presentation.
A checked closed bounded computation (no accepted code through m) gives
an actual original ACA0 derivation of well-foundedness of the cut at
the even code 2m. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
namespace L2Logic.ACA0.Context
open L2Logic.L2 L2Logic.CodedOmega
open PALogic.Spec.PA PALogic.PRRepresentation PALogic.PAControls
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open scoped Aperture.PRA.Packed
open Aperture.PRA.Packed.ConditionalOrder
open Aperture.PRA.Object (Tm Fm)
open OrdinalProperties.Goodstein.Coded (v2 twoEqRead)
variable {T : L2Logic.L2.Form→Prop} {Γ : List L2Logic.L2.Form}

def finiteCutDomain (p dom : PR 1) (r : PR 2) (m : Nat) :=
  graph (tagLeftCut dom (lessProgram p) r) (v2 (.var 1) (.num m)) (.num 1)

def finiteCutWO (p dom : PR 1) (r : PR 2) (m : Nat) :=
  wellOrderFormula (finiteCutDomain p dom r m) (taggedCutCompare p r)

theorem ordinaryLessGraph (a b : Term)
    (h : D T Γ (graph Object.naturalLess (v2 a b) (.num 1))) : D T Γ (.lt a b) := by
  apply graphConditionalLtValues Object.naturalLess (.proj 0) (.proj 1) _ (v2 a b) a b h (eqRefl _) (eqRefl _)
  intro M _ _ xs ok
  have e : xs=push (xs 0) (push (xs 1) Fin.elim0) := by
    funext i
    exact Fin.cases rfl (fun j=>Fin.cases rfl (fun k=>Fin.elim0 k) j) i
  rw [e] at ok
  rw [Equations.proj,Equations.proj]
  exact (Object.naturalLessModel _ _).mp ok

theorem finiteSourceLess (p dom : PR 1) (r : PR 2) (ρ : Nat→Term)
    (no : D T Γ (graph (seenProgram p) (fun _=>ρ 2) .zero))
    (dy : D T Γ (graph (tagLeftCut dom (lessProgram p) r) (v2 (ρ 1) (ρ 2)) (.num 1)))
    (cmp : D T Γ (graph (tagLess (lessProgram p) r) (v2 (ρ 0) (ρ 1)) (.num 1))) :
    D T Γ (.lt (ρ 0) (ρ 1)) := by
  have v (i:Nat):D T Γ (termGraph (.var i) ρ (ρ i)):=(termVar i ρ (ρ i) Γ).mpr (eqRefl _)
  have one : D T Γ (termGraph (.succ .zero) ρ (.num 1)) := termSuccGraph ρ .zero .zero (termZeroGraph _)
  have nz : D T Γ (translate ρ (.eq (Tm.one (seenProgram p) (.var 2)) .zero)) :=
    (translateOpEqValues (seenProgram p) (fun _=>.var 2) .zero ρ (fun _=>ρ 2) .zero
      (fun _=>v 2) (termZeroGraph _)).mpr no
  have h := praLiteralTransfer (T:=T) (Object.literalFiniteLeftCut p dom r) ρ
  change D T [] (.imp (translate ρ (.eq (Tm.one (seenProgram p) (.var 2)) .zero))
    (.imp (translate ρ (.eq (Tm.two (tagLeftCut dom (lessProgram p) r) (.var 1) (.var 2)) (.succ .zero)))
      (.imp (translate ρ (.eq (Tm.two (tagLess (lessProgram p) r) (.var 0) (.var 1)) (.succ .zero)))
        (translate ρ (.eq (Tm.two Object.naturalLess (.var 0) (.var 1)) (.succ .zero)))))) at h
  let dr := twoEqRead (T:=T) (Γ:=Γ) (tagLeftCut dom (lessProgram p) r) (.var 1) (.var 2) (.succ .zero) ρ _ _ _ (v 1) (v 2) one
  let cr := twoEqRead (T:=T) (Γ:=Γ) (tagLess (lessProgram p) r) (.var 0) (.var 1) (.succ .zero) ρ _ _ _ (v 0) (v 1) one
  let rr := twoEqRead (T:=T) (Γ:=Γ) Object.naturalLess (.var 0) (.var 1) (.succ .zero) ρ _ _ _ (v 0) (v 1) one
  exact ordinaryLessGraph _ _ (rr.mp (mp (mp (mp (weaken h (by simp)) nz) (dr.mpr dy)) (cr.mpr cmp)))

private theorem finiteDomainFresh (p dom : PR 1) (r : PR 2) (m x : Nat) (h1:x≠1) :
    x∉(finiteCutDomain p dom r m).freeNumVars :=
  graphFreshNumber _ _ _ x
    (fun i=>Fin.cases (by simp [Term.vars,h1]) (fun j=>Fin.cases
      (by simp [PALogic.PATrace.vars_num]) (fun k=>Fin.elim0 k) j) i)
    (by simp [Term.num,Term.vars])

private theorem finiteBadFresh (p dom : PR 1) (r : PR 2) (m x : Nat) :
    x∉(badGraph (finiteCutDomain p dom r m) (taggedCutCompare p r)).freeNumVars := by
  have hcmp (h1:x≠1) (h2:x≠2) : x∉(taggedCutCompare p r).freeNumVars :=
    graphFreshNumber _ _ _ x
      (fun i=>Fin.cases (by simp [Term.vars,h2]) (fun j=>Fin.cases (by simp [Term.vars,h1]) (fun k=>Fin.elim0 k) j) i)
      (by simp [Term.num,Term.vars])
  by_cases h0:x=0
  · subst x
    simp [badGraph,totalGraph,singleGraph,legalGraph,descendingGraph,L2.Form.and,L2.Form.ex0,L2.Form.freeNumVars,List.mem_filter]
  by_cases h1:x=1
  · subst x
    simp [badGraph,totalGraph,singleGraph,legalGraph,descendingGraph,L2.Form.and,L2.Form.ex0,L2.Form.freeNumVars,List.mem_filter]
  by_cases h2:x=2
  · subst x
    simp [badGraph,totalGraph,singleGraph,legalGraph,descendingGraph,L2.Form.and,L2.Form.ex0,L2.Form.freeNumVars,List.mem_filter,
      g,gNext,graphMember,pairFormula,Term.vars,finiteDomainFresh p dom r m 2 (by decide)]
  · simp [badGraph,totalGraph,singleGraph,legalGraph,descendingGraph,L2.Form.and,L2.Form.ex0,L2.Form.freeNumVars,List.mem_filter,
      g,gNext,graphMember,pairFormula,Term.vars,h0,h1,h2,hcmp h1 h2,finiteDomainFresh p dom r m x h1]

theorem finiteCutWellOrder (p dom : PR 1) (r : PR 2) (m : Nat)
    (no : unary (seenProgram p) m=0) : D T [] (finiteCutWO p dom r m) := by
  let B := badGraph (finiteCutDomain p dom r m) (taggedCutCompare p r)
  have contra : D T [B] L2.Form.bot := by
    have bad : D T [B] B := hyp (by simp)
    have total : D T [B] totalGraph := mp ((under T [B]).and_left _ _) bad
    have rest := mp ((under T [B]).and_right _ _) bad
    have last := mp ((under T [B]).and_right _ _) rest
    have leg : D T [B] (legalGraph (finiteCutDomain p dom r m)) := mp ((under T [B]).and_left _ _) last
    have desc : D T [B] (descendingGraph (taggedCutCompare p r)) := mp ((under T [B]).and_right _ _) last
    have fresh : ∀ x,∀ q∈[B],x∉q.freeNumVars := by
      intro x q h
      have e:q=B:=by simpa using h
      rw [e]
      exact finiteBadFresh p dom r m x
    have d : D T [B] natGraphDesc := by
      apply gen0
      · apply gen0
        · apply gen0
          · apply introImp
            apply introImp
            let Δ := [B]++[g 0 1]++[gNext]
            have ext : ∀ q∈[B],q∈Δ := fun q h=>List.mem_append_left _ (List.mem_append_left _ h)
            have a : D T Δ (g 0 1) := hyp (by simp [Δ])
            have b : D T Δ gNext := hyp (by simp [Δ])
            have dy : D T Δ (finiteCutDomain p dom r m) :=
              mp (all0Self (all0Self (weaken leg ext))) a
            have cmp := mp (mp (all0Self (all0Self (all0Self (weaken desc ext)))) a) b
            let ρ : Nat→Term := fun k=>if k=0 then .var 2 else if k=1 then .var 1 else .num m
            have h := numeralDerives (seenProgram p) (fun _=>m)
            have ee : (seenProgram p).eval (fun _=>m)=unary (seenProgram p) m := by
              unfold unary
              congr 1
              funext i
              exact Fin.cases rfl (fun j=>Fin.elim0 j) i
            rw [ee,no] at h
            have nz : D T Δ (graph (seenProgram p) (fun _=>ρ 2) .zero) := liftPA h
            exact finiteSourceLess p dom r ρ nz dy cmp
          · exact fresh 2
        · exact fresh 1
      · exact fresh 0
    exact codedNatDescentContradiction total d (fun q h=>⟨fresh 0 q h,fresh 1 q h,fresh 2 q h,fresh 6 q h⟩)
  have imp : D T [] (.imp B L2.Form.bot) := introImp contra
  have neg : D T [] (.neg B) :=
    (under T []).mp ((under T []).contrapos imp) ((under T []).mp ((under T []).dni _) (eqRefl .zero))
  exact gen1 neg (by simp)

#print axioms finiteCutWellOrder
end L2Logic.ACA0.Context
