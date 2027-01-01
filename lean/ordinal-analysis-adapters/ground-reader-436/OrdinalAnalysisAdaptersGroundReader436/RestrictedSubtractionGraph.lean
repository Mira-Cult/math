import OrdinalAnalysisAdaptersGroundReader436.RestrictedSelectorGraph
import OrdinalAnalysisAdaptersGroundReader436.RestrictedPairOrder
import L2Logic.RCA0NumberRenaming

/-! Full literal truncated-subtraction correctness in the restricted
calculus, including the saturated zero branch that the earlier
positive-output comparison proof did not need. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
namespace Ground.Tuple.Edge.SubtractionGraph
open L2Logic.L2 L2Logic.RCA0 L2Logic.RCA0.Context LogicCommon.Hilbert
open L2Logic.ACA0.Context (graph)
open L2Logic.ACA0.PRWellFoundedness
open Aperture.Code
open PALogic.Spec.PA (Term)
open Ground.Tuple.Edge.TraceArithmetic (safe obtainEx assumeF replace unique slotIntro modulus residue lastSlotAt)
variable {Γ : List Form}

private def predShift (x : Nat) : Nat :=
  if x=12 then 19 else if x=13 then 18 else if 14≤x then x+6 else x
private theorem predShiftInject : Function.Injective predShift := by
  intro x y h
  by_cases a : x=12 <;> by_cases b : y=12 <;>
    by_cases c : x=13 <;> by_cases d : y=13 <;>
    by_cases e : 14≤x <;> by_cases g : 14≤y <;>
    simp [predShift,a,b,c,d,e,g] at h <;> omega

private theorem shiftedPred :
    Derives false (.imp predecessor
      (.or (.and (.eq (v 20) .zero) (.eq (v 19) .zero))
        (.eq (v 20) (.succ (v 19))))) :=
  L2Logic.RCA0.Rename.derives predShift predShiftInject SelectorGraph.actualPredLaw

def predecessorResult : Form :=
  .or (.and (.eq (v 18) .zero) (.eq (v 19) .zero)) (.eq (v 18) (.succ (v 19)))

theorem decrementLawBoth : D [] (.imp decrement predecessorResult) := by
  apply assumeF
  intro d
  apply obtainEx d (by decide) (by decide)
  intro e
  have cases := mp (lift shiftedPred) (right e)
  refine mp ((under _).or_elim (assumeF ?_) (assumeF ?_)) cases
  · intro z
    exact (under _).or_inl (pair (eqTrans (more _ (left e)) (left z)) (right z))
  · intro u
    exact (under _).or_inr (eqTrans (more _ (left e)) u)

private def inside (i : Term) := Form.lt i (.succ (v 13))

/-- Zero says the subtrahend has already reached the minuend. Positive
values retain the exact unsaturated addition equation. -/
def minusSpec (i b u : Term) : Form :=
  .and (.imp (.eq u .zero) (.lt b (.succ i)))
    (.imp (.neg (.eq u .zero)) (.eq b (.add i u)))

def correct (i u : Term) : Form := minusSpec i (v 14) u

private def invariant (i : Term) :=
  Form.all0 6 (.imp (.lt (v 6) (modulus i))
    (.all0 7 (.imp (.lt (v 7) (.succ (v 15)))
      (.imp (residue i (v 6) (v 7)) (.imp (inside i) (correct i (v 6)))))))

private def readsAt (i u : Term) := Form.imp (invariant i)
  (.imp (slot 15 i u) (.imp (inside i) (correct i u)))

private theorem read : D [] (readsAt (v 4) (v 18)) := by
  apply assumeF
  intro d
  apply assumeF
  intro b
  have inst := all0Elim d (v 18) (safe rfl)
  have g := mp (more _ inst) (left b)
  apply obtainEx (right b) (by decide) (by decide)
  intro h
  exact mp (mp (more _ (all0Elim g (v 11) (safe rfl))) (left h)) (right h)

private theorem readFinal : D [] (readsAt (v 13) (v 12)) := by
  have closed := Derives.gen0 4 (Derives.gen0 18 (p:=readsAt (v 4) (v 18)) read)
  exact all0Elim (all0Elim (lift closed) (v 13) (safe rfl)) (v 12) (safe rfl)

private def first := beginAt 15 (.eq (v 14) (v 18))
private def moves := advance 15 (v 13) decrement

private theorem start : D [] (.imp first (invariant .zero)) := by
  apply assumeF
  intro d
  apply obtainEx d (by decide) (by decide)
  intro e
  refine gen0 (assumeF ?_) (by decide)
  intro lt
  refine gen0 (assumeF ?_) (by decide)
  intro bd
  apply assumeF
  intro eq
  have hit := slotIntro .zero (.inl rfl) (more _ (more _ lt)) (more _ bd) eq
  have val := unique (more _ (more _ (more _ (left e)))) hit (by decide)
  have done := eqTrans (more _ (more _ (more _ (right e)))) val
  apply assumeF
  intro _
  apply L2Logic.RCA0.Context.pair
  · apply assumeF
    intro z
    exact ltSuccFromEq (eqTrans (more _ (more _ done)) z)
  · apply assumeF
    intro _
    exact eqTrans (more _ (more _ done)) (eqSymm (lift (zero_add _)))

private theorem strongStep
    (dec : D Γ decrement) (current : D Γ (correct (v 4) (v 18)))
    (tr : D Γ (slot 15 (.succ (v 4)) (v 19)))
    (next : D Γ (slot 15 (.succ (v 4)) (v 6))) :
    D Γ (correct (.succ (v 4)) (v 6)) := by
  have same := unique tr next (by decide)
  have cases := mp (lift decrementLawBoth) dec
  apply L2Logic.RCA0.Context.pair
  · apply assumeF
    intro newZero
    refine mp ((under _).or_elim (assumeF ?_) (assumeF ?_)) (more _ cases)
    · intro zero
      exact ltSuccRight (mp (left (more _ (more _ current))) (left zero))
    · intro succ
      have predZero : D (Γ ++ [Form.eq (v 6) .zero] ++ [Form.eq (v 18) (.succ (v 19))]) (.eq (v 19) .zero) :=
        eqTrans (more _ (more _ same)) (more _ newZero)
      have one := eqTrans succ (congrSucc predZero)
      have oldNonzero := replace (eqSymm one) (.neg (.eq (v 99) .zero))
        (safe rfl) (safe rfl) (lift (.ax (.pa1 .zero) trivial trivial))
      have old := mp (right (more _ (more _ current))) oldNonzero
      have e := eqTrans old (eqTrans (congrAddRight (v 4) one)
        (eqTrans (lift (.ax (.pa4 (v 4) .zero) trivial trivial))
          (congrSucc (lift (.ax (.pa3 (v 4)) trivial trivial)))))
      exact ltSuccFromEq e
  · apply assumeF
    intro newPositive
    refine mp ((under _).or_elim (assumeF ?_) (assumeF ?_)) (more _ cases)
    · intro zero
      have nextZero := eqTrans (eqSymm (more _ (more _ same))) (right zero)
      exact absurdTo (more _ newPositive) nextZero
    · intro succ
      have exactSucc := eqTrans succ (congrSucc (more _ (more _ same)))
      have oldPositive := replace (eqSymm exactSucc) (.neg (.eq (v 99) .zero))
        (safe rfl) (safe rfl) (lift (.ax (.pa1 (v 6)) trivial trivial))
      have old := mp (right (more _ (more _ current))) oldPositive
      exact eqTrans old (eqTrans (congrAddRight (v 4) exactSucc)
        (eqTrans (lift (.ax (.pa4 (v 4) (v 6)) trivial trivial))
          (eqSymm (lift (succ_add (v 4) (v 6))))))

private theorem transition : D [] (.imp moves (.imp (invariant (v 4)) (invariant (.succ (v 4))))) := by
  apply assumeF
  intro mov
  apply assumeF
  intro ih
  refine gen0 (assumeF ?_) (by decide)
  intro lt
  refine gen0 (assumeF ?_) (by decide)
  intro bd
  apply assumeF
  intro eq
  have hit := slotIntro (.succ (v 4)) (.inr rfl) (more _ (more _ lt)) (more _ bd) eq
  apply assumeF
  intro guard
  have less := mp ((under _).iff_mp (lift (succLtSucc (v 4) (v 13)))) guard
  have step := mp (more _ (more _ (more _ (more _ (more _ (all0Elim mov (v 4) (safe rfl))))))) less
  apply obtainEx step (by decide) (by decide)
  intro ex
  apply obtainEx ex (by decide) (by decide)
  intro row
  have inst := mp (mp (lift read) (more _ (more _ (more _ (more _ (more _ (more _ ih))))))) (left row)
  have current := mp inst (more _ (more _ (ltSuccRight less)))
  exact strongStep (right (right row)) current (left (right row))
    (more _ (more _ (more _ hit)))

private theorem inductionLaw : D [] (.imp first (.imp moves (invariant (v 13)))) := by
  apply assumeF
  intro init
  apply assumeF
  intro mov
  have res := ind (p:=invariant (v 4)) (x:=4) ((sigmaExact _).mp rfl)
    (safe rfl) (safe rfl) (more moves (mp (lift start) init))
    (mp (more _ (mp (lift transition) mov)) (hyp (by simp))) (by decide)
  exact all0Elim res (v 13) (safe rfl)

theorem subtractionBoth : D [] (.imp subtract (correct (v 13) (v 12))) := by
  apply assumeF
  intro d
  apply obtainEx d (by decide) (by decide)
  intro ex
  apply obtainEx ex (by decide) (by decide)
  intro h
  have last := lastSlotAt (.inl rfl) (right (right h)) (by decide)
  have valid := mp (mp (lift inductionLaw) (left h)) (left (right h))
  have readOut := mp (mp (lift readFinal) valid) last
  exact mp readOut (ltSuccFromEq (eqRefl _))

/-- Actual original minus program graph. This additional zero case is
the arithmetic half of the eqIf tie test. -/
theorem actualMinusLaw :
    Derives false (.imp (graph minus (pairTerms (v 13) (v 14)) (v 12))
      (correct (v 13) (v 12))) := subtractionBoth

#print axioms decrementLawBoth
#print axioms actualMinusLaw
end Ground.Tuple.Edge.SubtractionGraph
