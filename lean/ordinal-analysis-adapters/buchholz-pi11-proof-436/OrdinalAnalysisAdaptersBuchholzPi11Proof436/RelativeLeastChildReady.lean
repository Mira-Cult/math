import OrdinalAnalysisAdaptersBuchholzPi11Proof436.NatAccessibilityReady
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
namespace ParameterFreeReaders.Buchholz.ID

theorem relSubAtZero (R : Formula) (hR : ∀ n∈R.free,n<2) :
    R.subst (subLift (argSub (.var 0)))=R := by
  calc
    _=R.subst NTerm.var := by
      apply Formula.subst_congr
      intro n hn
      have h:=hR n hn
      have hc : n=0 ∨ n=1 := by omega
      rcases hc with rfl|rfl <;> rfl
    _=R := Formula.subst_var R

theorem relationOperatorNegAt (i : Nat) (R : Formula) (hR : ∀ n∈R.free,n<2) :
    (ND.relationOperator i R).neg.at (.var 0)=.ex (.conj R (.row i (.var 0) false)) := by
  simp only [ND.relationOperator,Formula.at,Formula.subst,Formula.neg,Formula.neg_neg,relSubAtZero R hR]
  rfl

theorem relativeBadAtZero (i : Nat) (R : Formula) (hR : ∀ n∈R.free,n<2) :
    (.disj (.ex (.conj R (.row i (.var 0) false))) (.row i (.var 0) true) : Formula).at (.var 0)=
      .disj (.ex (.conj R (.row i (.var 0) false))) (.row i (.var 0) true) := by
  simp only [Formula.at,Formula.subst,relSubAtZero R hR]
  rfl

theorem relationOperatorSubNeg (i : Nat) (R : Formula) (hR : ∀ n∈R.free,n<2) :
    ((ND.relationOperator i R).subst (argSub (.var 0))).neg=.ex (.conj R (.row i (.var 0) false)) := by
  rw [←Formula.neg_subst]
  exact relationOperatorNegAt i R hR

theorem shiftParamSubZeroNeg (Q : Formula) :
    (Q.shiftParams.subst (argSub (.var 0))).neg=Q.neg := by
  exact congrArg Formula.neg (Formula.shiftParams_at_var Q)

theorem leastRelTemplateExpanded (i lt : Nat) (R : Formula) (hR : ∀ n∈R.free,n<2) :
    ND.leastWitness lt (.conj R (.row i (.var 0) false))=.ex (ND.minRelBad i lt R (.var 0) (.var 1)) :=
  ND.leastRelTemplate i lt R hR

theorem leastRelTemplateShift (i lt : Nat) (R : Formula) (hR : ∀ n∈R.free,n<2) :
    ND.leastWitness lt (Formula.conj R (.row i (.var 0) false)).shiftParams=
      (.ex (ND.minRelBad i lt R (.var 0) (.var 1)) : Formula).rename Nat.succ := by
  rw [←leastRelTemplateExpanded i lt R hR,ND.leastWitnessShift]
attribute [local simp] leastRelTemplateShift
attribute [local simp] relationOperatorSubNeg shiftParamSubZeroNeg leastRelTemplateExpanded
attribute [local simp] relationOperatorNegAt relativeBadAtZero relSubAtZero Formula.neg_neg Formula.shiftParams_at_var ND.leastWitnessShift
attribute [local simp] ND.relationBadChild Formula.neg Formula.subst Formula.at ND.minRelBadSubst
derive_ready_relative ND.relationInaccessible
derive_ready_relative ND.relationLeastChild
derive_ready_relative ND.leastRelAt
end ParameterFreeReaders.Buchholz.ID
