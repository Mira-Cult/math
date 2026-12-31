import L2Logic.CodedWellOrder
import L2Logic.ArithmeticLeastWitness
import L2Logic.AlphaRename

/-! The original ACA0 arithmetic least-number principle excludes a
total coded graph whose edges strictly decrease in the ordinary natural
number order. No external well-foundedness assertion is used. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.Context
open L2Logic.L2 L2Logic.CodedOmega PALogic.Spec.PA PALogic.PAControls
variable {T : L2Logic.L2.Form→Prop} {Γ : List L2Logic.L2.Form}

def rangeAt (u : Term) : L2.Form := .ex0 0 (graphMember 0 3 (.var 0) u)
def natGraphDesc : L2.Form := descendingGraph (.lt (.var 2) (.var 1))
def rangeLeastBody : L2.Form :=
  .and (rangeAt (.var 1)) (indPrefix 6 1 (.neg (rangeAt (.var 6))))

theorem rangeNonempty (total : D T Γ totalGraph)
    (fresh : ∀ q∈Γ,1∉q.freeNumVars) :
    D T Γ (.ex0 1 (rangeAt (.var 1))) := by
  change D T Γ (.all0 0 (.ex0 1 (g 0 1))) at total
  have ex : D T Γ (.ex0 1 (graphMember 0 3 .zero (.var 1))) :=
    all0Elim total .zero (by simp [g,graphMember,pairFormula,L2.Form.ex0,L2.Form.and,SafeSubst0,Term.vars])
  apply ex0Elim ex _ fresh (by decide)
  let Δ := Γ++[graphMember 0 3 .zero (.var 1)]
  have h : D T Δ (graphMember 0 3 .zero (.var 1)) := hyp (by simp [Δ])
  have r : D T Δ (rangeAt (.var 1)) := ex0Intro (x:=0) (s:=.zero) (by simp [graphMember,pairFormula,L2.Form.ex0,L2.Form.and,SafeSubst0,Term.vars]) h
  exact ex0Intro (x:=1) (s:=.var 1) (safeNumSelf _ _) (by simpa only [substNumSelf] using r)

theorem rangeLeast (total : D T Γ totalGraph)
    (fresh1 : ∀ q∈Γ,1∉q.freeNumVars)
    (fresh6 : ∀ q∈Γ,6∉q.freeNumVars) :
    D T Γ (.ex0 1 rangeLeastBody) := by
  have ex := rangeNonempty total fresh1
  apply leastWitness (x:=6) (y:=1) (p:=rangeAt (.var 6))
    (by decide) (by simp [rangeAt,graphMember,pairFormula,L2.Form.ex0,L2.Form.and,IsArith]) (by decide)
    (by simp [rangeAt,graphMember,pairFormula,L2.Form.ex0,L2.Form.and,SafeSubst0,Term.vars]) fresh6 fresh1 (by decide)
  exact ex

theorem codedNatDescentContradiction (total : D T Γ totalGraph)
    (desc : D T Γ natGraphDesc)
    (fresh : ∀ q∈Γ,0∉q.freeNumVars ∧ 1∉q.freeNumVars ∧ 2∉q.freeNumVars ∧ 6∉q.freeNumVars) :
    D T Γ L2.Form.bot := by
  have least := rangeLeast total (fun q h=>(fresh q h).2.1) (fun q h=>(fresh q h).2.2.2)
  apply ex0Elim least _ (fun q h=>(fresh q h).2.1) (by decide)
  let Δ:=Γ++[rangeLeastBody]
  have ext : ∀ q∈Γ,q∈Δ:=fun q h=>List.mem_append_left _ h
  have rb : D T Δ rangeLeastBody := hyp (by simp [Δ])
  have r : D T Δ (rangeAt (.var 1)) := mp ((under T Δ).and_left _ _) rb
  have pp : D T Δ (indPrefix 6 1 (.neg (rangeAt (.var 6)))) := mp ((under T Δ).and_right _ _) rb
  change D T Δ (.ex0 0 (g 0 1)) at r
  apply ex0Elim r
  · let Ξ:=Δ++[g 0 1]
    have ext2 : ∀ q∈Δ,q∈Ξ:=fun q h=>List.mem_append_left _ h
    have a : D T Ξ (g 0 1) := hyp (by simp [Ξ])
    have t : D T Ξ totalGraph := weaken total (fun q h=>ext2 q (ext q h))
    have nxt : D T Ξ (.ex0 1 (graphMember 0 3 (.succ (.var 0)) (.var 1))) :=
      all0Elim t (.succ (.var 0)) (by simp [g,graphMember,pairFormula,L2.Form.ex0,L2.Form.and,SafeSubst0,Term.vars])
    have nxt' : D T Ξ (.ex0 2 gNext) :=
      ex0Rename (x:=1) (y:=2) (p:=graphMember 0 3 (.succ (.var 0)) (.var 1))
        (by decide) (by decide) (by decide) (by decide) nxt
    apply ex0Elim nxt'
    · let Ω:=Ξ++[gNext]
      have ext3 : ∀ q∈Ξ,q∈Ω:=fun q h=>List.mem_append_left _ h
      have d : D T Ω natGraphDesc := weaken desc (fun q h=>ext3 q (ext2 q (ext q h)))
      have b : D T Ω gNext := hyp (by simp [Ω])
      have lt : D T Ω (.lt (.var 2) (.var 1)) :=
        mp (mp (all0Self (all0Self (all0Self d))) (weaken a ext3)) b
      have pre :=  weaken pp (fun q h=>ext3 q (ext2 q h))
      have avoid : D T Ω (.neg (rangeAt (.var 2))) :=
        mp (all0Elim pre (.var 2) (by simp [rangeAt,graphMember,pairFormula,L2.Form.ex0,L2.Form.and,SafeSubst0,Term.vars])) lt
      have range : D T Ω (rangeAt (.var 2)) :=
        ex0Intro (x:=0) (s:=.succ (.var 0)) (by simp [graphMember,pairFormula,L2.Form.ex0,L2.Form.and,SafeSubst0,Term.vars]) b
      exact mp (mp ((under T Ω).ex_falso _ _) avoid) range
    · intro q hq
      rcases List.mem_append.mp hq with hq|hq
      · rcases List.mem_append.mp hq with hq|hq
        · exact (fresh _ hq).2.2.1
        · have e:q=rangeLeastBody:=by simpa using hq
          subst q;decide
      · have e:q=g 0 1:=by simpa using hq
        subst q;decide
    · decide
  · intro q hq
    rcases List.mem_append.mp hq with hq|hq
    · exact (fresh _ hq).1
    · have e:q=rangeLeastBody:=by simpa using hq
      subst q;decide
  · decide

#print axioms codedNatDescentContradiction
end L2Logic.ACA0.Context
