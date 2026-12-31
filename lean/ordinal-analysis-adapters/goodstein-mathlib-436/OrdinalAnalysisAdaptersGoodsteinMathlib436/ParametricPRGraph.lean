import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativeCodedGraphFiber
import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativeGoodsteinWOFresh

/-! Generic object-level coded descending graphs of a binary PR program;
the first input is held fixed in variable 4. The local source premises
are exactly the domain and edge proofs. No external well-foundedness,
model-satisfaction assumption or program-totality premise occurs. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
namespace L2Logic.ACA0.Context
open L2Logic.L2 L2Logic.CodedOmega
open PALogic.Spec.PA PALogic.PRRepresentation PALogic.PAControls
open Aperture.Bridge
open Aperture.PRA.Object (fiberTest)
open OrdinalProperties.Goodstein.Coded (v2)
variable {T : L2Logic.L2.Form→Prop} {Γ : List L2Logic.L2.Form}

def paramSpec (f : PR 2) := fiberSpec f (.var 4) 0 10
def paramGraph (f : PR 2) (i u : Term) := graph f (v2 (.var 4) i) u

theorem paramSpecFresh (f : PR 2) (x : Nat) (h : x ≠ 4) :
    x∉(paramSpec f).freeNumVars := by
  by_cases e : x=10
  · subst x
    simp [paramSpec,fiberSpec,L2.Form.freeNumVars]
  · change x∉(L2.Form.all0 10 (.iff (.mem (.var 10) 0)
      (graph (fiberTest f) (v2 (.var 10) (.var 4)) (.num 1)))).freeNumVars
    have hf : x∉(graph (fiberTest f) (v2 (.var 10) (.var 4)) (.num 1)).freeNumVars :=
      graphFreshNumber _ _ _ x
        (fun i=>Fin.cases (by simp [Term.vars,e]) (fun j=>Fin.cases (by simp [Term.vars,h]) (fun k=>Fin.elim0 k) j) i)
        (by simp [Term.num,Term.vars])
    simp [L2.Form.iff,L2.Form.and,L2.Form.freeNumVars,Term.vars,List.mem_filter,e,hf]

theorem paramGraphTotal (f : PR 2) (spec : D T Γ (paramSpec f))
    (fresh : ∀ q∈Γ,0∉q.freeNumVars) : D T Γ totalGraph := by
  change D T Γ (.all0 0 (.ex0 1 (g 0 1)))
  apply gen0
  · apply withGraphValue f (v2 (.var 4) (.var 0)) _ [3]
    intro y hy p
    let Δ:=Γ++[paramGraph f (.var 0) (.var y)]
    have s : D T Δ (paramSpec f) := weaken spec (fun q h=>List.mem_append_left _ h)
    have b : D T Δ (graphMember 0 3 (.var 0) (.var y)) :=
      (graphMemberFiber f (.var 4) (.var 0) (.var y) 0 10 3 s
        (by decide) (by decide)
        (by simpa [Term.vars] using fun e : 3=y => hy (by simp [←e]))).mpr p
    have safe : SafeSubst0 1 (.var y) (g 0 1) :=
      safeVarOfNoBind 1 y _ (by simpa [g,graphMember,pairFormula,boundNums,L2.Form.and,L2.Form.ex0] using hy)
    apply ex0Intro safe
    simpa [Δ,paramGraph,g,graphMember,pairFormula,L2.Form.and,L2.Form.ex0,L2.Form.subst0,Term.subst] using b
  · exact fresh

theorem paramGraphSingle (f : PR 2) (spec : D T Γ (paramSpec f))
    (fresh : ∀ x≤2, ∀ q∈Γ,x∉q.freeNumVars) : D T Γ singleGraph := by
  change D T Γ (.all0 0 (.all0 1 (.all0 2 (.imp (g 0 1) (.imp (g 0 2) (.eq (.var 1) (.var 2)))))))
  apply gen0
  · apply gen0
    · apply gen0
      · apply introImp
        apply introImp
        let Δ:=Γ++[g 0 1]++[g 0 2]
        have s : D T Δ (paramSpec f) := weaken spec (fun q h=>List.mem_append_left _ (List.mem_append_left _ h))
        have a : D T Δ (paramGraph f (.var 0) (.var 1)) :=
          (graphMemberFiber f (.var 4) (.var 0) (.var 1) 0 10 3 s (by decide) (by decide) (by decide)).mp (hyp (by simp [Δ,g]))
        have b : D T Δ (paramGraph f (.var 0) (.var 2)) :=
          (graphMemberFiber f (.var 4) (.var 0) (.var 2) 0 10 3 s (by decide) (by decide) (by decide)).mp (hyp (by simp [Δ,g]))
        exact compileFunctional f Δ _ _ _ a b
      · exact fresh 2 (by decide)
    · exact fresh 1 (by decide)
  · exact fresh 0 (by decide)

theorem paramGraphLegal (f : PR 2) (dom : L2.Form) (spec : D T Γ (paramSpec f))
    (fresh : ∀ x≤2, ∀ q∈Γ,x∉q.freeNumVars)
    (localDom : ∀ Δ, (∀ q∈Γ,q∈Δ) → D T Δ (paramGraph f (.var 0) (.var 1)) → D T Δ dom) :
    D T Γ (legalGraph dom) := by
  change D T Γ (.all0 0 (.all0 1 (.imp (g 0 1) dom)))
  apply gen0
  · apply gen0
    · apply introImp
      let Δ:=Γ++[g 0 1]
      have ext : ∀ q∈Γ,q∈Δ:=fun q h=>List.mem_append_left _ h
      have a : D T Δ (paramGraph f (.var 0) (.var 1)) :=
        (graphMemberFiber f (.var 4) (.var 0) (.var 1) 0 10 3 (weaken spec ext)
          (by decide) (by decide) (by decide)).mp (hyp (by simp [Δ,g]))
      exact localDom Δ ext a
    · exact fresh 1 (by decide)
  · exact fresh 0 (by decide)

theorem paramGraphDescending (f : PR 2) (cmp : L2.Form) (spec : D T Γ (paramSpec f))
    (fresh : ∀ x≤2, ∀ q∈Γ,x∉q.freeNumVars)
    (localStep : ∀ Δ, (∀ q∈Γ,q∈Δ) → D T Δ (paramGraph f (.var 0) (.var 1)) →
      D T Δ (paramGraph f (.succ (.var 0)) (.var 2)) → D T Δ cmp) :
    D T Γ (descendingGraph cmp) := by
  change D T Γ (.all0 0 (.all0 1 (.all0 2 (.imp (g 0 1) (.imp gNext cmp)))))
  apply gen0
  · apply gen0
    · apply gen0
      · apply introImp
        apply introImp
        let Δ:=Γ++[g 0 1]++[gNext]
        have ext : ∀ q∈Γ,q∈Δ:=fun q h=>List.mem_append_left _ (List.mem_append_left _ h)
        have s := weaken spec ext
        have a : D T Δ (paramGraph f (.var 0) (.var 1)) :=
          (graphMemberFiber f (.var 4) (.var 0) (.var 1) 0 10 3 s (by decide) (by decide) (by decide)).mp (hyp (by simp [Δ,g]))
        have b : D T Δ (paramGraph f (.succ (.var 0)) (.var 2)) :=
          (graphMemberFiber f (.var 4) (.succ (.var 0)) (.var 2) 0 10 3 s (by decide) (by decide) (by decide)).mp (hyp (by simp [Δ,gNext]))
        exact localStep Δ ext a b
      · exact fresh 2 (by decide)
    · exact fresh 1 (by decide)
  · exact fresh 0 (by decide)

/-- Actual source proof of exclusion of a primitive-recursive descending
chain from an asserted coded well-order, with all scope and local
source-proof obligations separated. -/
theorem paramGraphContradiction (f : PR 2) (dom cmp : L2.Form)
    (wo : D T Γ (wellOrderFormula dom cmp))
    (fresh : ∀ x≤2, ∀ q∈Γ,x∉q.freeNumVars)
    (setFresh : ∀ q∈Γ,0∉q.freeSetVars)
    (localDom : ∀ Δ, (∀ q∈Γ,q∈Δ) → D T Δ (paramGraph f (.var 0) (.var 1)) → D T Δ dom)
    (localStep : ∀ Δ, (∀ q∈Γ,q∈Δ) → D T Δ (paramGraph f (.var 0) (.var 1)) →
      D T Δ (paramGraph f (.succ (.var 0)) (.var 2)) → D T Δ cmp) :
    D T Γ L2.Form.bot := by
  let Δ := Γ++[paramSpec f]
  have ext : ∀ q∈Γ,q∈Δ := fun q h=>List.mem_append_left _ h
  have s : D T Δ (paramSpec f) := hyp (by simp [Δ])
  have wf : ∀ x≤2,∀ q∈Δ,x∉q.freeNumVars := by
    intro x hx q hq
    rcases List.mem_append.mp hq with hq|hq
    · exact fresh x hx q hq
    · have e:q=paramSpec f:=by simpa using hq
      rw [e]
      exact paramSpecFresh f x (by omega)
  have bad : D T Δ (badGraph dom cmp) :=
    (under T Δ).and_intro (paramGraphTotal f s (wf 0 (by decide)))
      ((under T Δ).and_intro (paramGraphSingle f s wf)
        ((under T Δ).and_intro (paramGraphLegal f dom s wf (fun Ξ ext' =>
          localDom Ξ (fun q h=>ext' q (ext q h))))
          (paramGraphDescending f cmp s wf (fun Ξ ext' =>
            localStep Ξ (fun q h=>ext' q (ext q h))))))
  have nb : D T Δ (.neg (badGraph dom cmp)) := all1Self (weaken wo ext)
  have bot : D T Δ L2.Form.bot := mp (mp ((under T Δ).ex_falso _ _) nb) bad
  have ex : D T Γ (.ex1 0 (paramSpec f)) := fiberSpecDerives f (.var 4) 0 10
  exact ex1Elim ex bot setFresh (by decide)

#print axioms paramGraphContradiction
end L2Logic.ACA0.Context
