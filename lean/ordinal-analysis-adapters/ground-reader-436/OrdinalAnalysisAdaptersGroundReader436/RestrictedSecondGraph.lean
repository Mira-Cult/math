import OrdinalAnalysisAdaptersGroundReader436.RestrictedSecondInvariant
import OrdinalAnalysisAdaptersGroundReader436.RestrictedTriangleGraph
/-! Checked bounded induction through the original second-coordinate
projection's actual primitive recursion trace. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
namespace Ground.Tuple.Edge.SecondGraph
open L2Logic.L2 L2Logic.RCA0 L2Logic.RCA0.Context LogicCommon.Hilbert
open L2Logic.ACA0.Context (graph)
open L2Logic.ACA0.PRWellFoundedness
open Aperture.Bridge Aperture.Code
open PALogic.Spec.PA (Term)
open TraceArithmetic (safe obtainEx assumeF unique slotIntro modulus residue lastSlotAt)
open SecondInvariant (Has base unpack)
variable {Γ : List Form}
def secondStep := graph SecondStep.secondStepProgram (pairTerms (v 18) (v 17)) (v 19)
def secondInitial := beginAt 15 (.eq .zero (v 18))
def secondMoves := advance 15 (v 14) secondStep
def secondBlock := block 15 (v 14) (v 12) (.eq .zero (v 18)) secondStep

private def swap (a b n : Nat) := if n=a then b else if n=b then a else n
private theorem swapInv (a b n : Nat) : swap a b (swap a b n) = n := by
  by_cases h : a=b
  · subst b; simp [swap]; split <;> simp_all
  · by_cases j : n=a <;> by_cases k : n=b <;> simp [swap,j,k,h,Ne.symm h] at *
private theorem swapInject (a b : Nat) : Function.Injective (swap a b) :=
  fun x y e => by simpa only [swapInv] using congrArg (swap a b) e
private def stepFrame (x : Nat) := swap 2 18 (swap 1 17 x)
private theorem stepFrameInject : Function.Injective stepFrame :=
  (swapInject 2 18).comp (swapInject 1 17)

private def rawReply := Form.or
  (.and (.eq (v 5) (.succ (v 17))) (.eq (v 19) .zero))
  (.and (.neg (.eq (v 5) (.succ (v 17)))) (.eq (v 19) (.succ (v 18))))

private theorem frameLaw : Derives false
    (.imp SecondInvariant.tri (.imp secondStep rawReply)) :=
  L2Logic.RCA0.Rename.derives stepFrame stepFrameInject SecondStep.secondStepCanonical

private theorem stepAtFour :
    D [] (.imp SecondInvariant.tri (.imp (secondStep.subst0 17 (v 4)) SecondInvariant.reply)) :=
  all0Elim (lift (Derives.gen0 17 frameLaw)) (v 4) (safe rfl)

private theorem triangleWitness : D [] (.ex0 5 SecondInvariant.tri) := by
  have renamed : Derives false (.all0 20 (.ex0 5 (triangleFormula (v 20) (v 5)))) :=
    L2Logic.RCA0.Rename.derives (swap 21 5) (swapInject 21 5) triangleExists
  exact all0Elim (lift renamed) (.succ (v 18)) (safe rfl)

private theorem stepLaw :
    D [] (.imp (secondStep.subst0 17 (v 4))
      (.imp (Has (v 4) (v 18)) (Has (.succ (v 4)) (v 19)))) := by
  apply assumeF
  intro e
  apply assumeF
  intro ih
  apply obtainEx (lift triangleWitness) (by decide) (by decide)
  intro tri
  have reply := mp (mp (lift stepAtFour) tri) (more _ (more _ e))
  exact mp (mp (mp (lift SecondInvariant.stepArithmetic) (more _ ih)) tri) reply

private def inside (i : Term) := Form.lt i (.succ (v 14))
private def invariant (i : Term) :=
  Form.all0 6 (.imp (.lt (v 6) (modulus i))
    (.all0 7 (.imp (.lt (v 7) (.succ (v 15)))
      (.imp (residue i (v 6) (v 7)) (.imp (inside i) (Has i (v 6)))))))

private def readsAt (i u : Term) := Form.imp (invariant i)
  (.imp (slot 15 i u) (.imp (inside i) (Has i u)))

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

private theorem readFinal : D [] (readsAt (v 14) (v 12)) := by
  have closed := Derives.gen0 4 (Derives.gen0 18 (p:=readsAt (v 4) (v 18)) read)
  exact all0Elim (all0Elim (lift closed) (v 14) (safe rfl)) (v 12) (safe rfl)

private theorem start : D [] (.imp secondInitial (invariant .zero)) := by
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
  exact base (more _ done) (by decide)

private theorem strongStep
    (step : D Γ (secondStep.subst0 17 (v 4))) (current : D Γ (Has (v 4) (v 18)))
    (tr : D Γ (slot 15 (.succ (v 4)) (v 19)))
    (next : D Γ (slot 15 (.succ (v 4)) (v 6))) :
    D Γ (Has (.succ (v 4)) (v 6)) := by
  have same := unique tr next (by decide)
  have h := mp (mp (lift stepLaw) step) current
  exact TraceArithmetic.replace same (Has (.succ (v 4)) (v 99))
    (safe rfl) (safe rfl) h

private theorem transition : D [] (.imp secondMoves (.imp (invariant (v 4)) (invariant (.succ (v 4))))) := by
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
  have less := mp ((under _).iff_mp (lift (succLtSucc (v 4) (v 14)))) guard
  have step := mp (more _ (more _ (more _ (more _ (more _ (all0Elim mov (v 4) (safe rfl))))))) less
  apply obtainEx step (by decide) (by decide)
  intro ex
  apply obtainEx ex (by decide) (by decide)
  intro row
  have inst := mp (mp (lift read) (more _ (more _ (more _ (more _ (more _ (more _ ih))))))) (left row)
  have current := mp inst (more _ (more _ (ltSuccRight less)))
  exact strongStep (right (right row)) current (left (right row))
    (more _ (more _ (more _ hit)))

private theorem inductionLaw : D [] (.imp secondInitial (.imp secondMoves (invariant (v 14)))) := by
  apply assumeF
  intro init
  apply assumeF
  intro mov
  have res := ind (p:=invariant (v 4)) (x:=4) ((sigmaExact _).mp rfl)
    (safe rfl) (safe rfl) (more secondMoves (mp (lift start) init))
    (mp (more _ (mp (lift transition) mov)) (hyp (by simp))) (by decide)
  exact all0Elim res (v 14) (safe rfl)

theorem secondBlockLaw : D [] (.imp secondBlock (Has (v 14) (v 12))) := by
  apply assumeF
  intro d
  apply obtainEx d (by decide) (by decide)
  intro ex
  apply obtainEx ex (by decide) (by decide)
  intro h
  have last := lastSlotAt (.inr rfl) (right (right h)) (by decide)
  have valid := mp (mp (lift inductionLaw) (left h)) (left (right h))
  have readOut := mp (mp (lift readFinal) valid) last
  exact mp readOut (ltSuccFromEq (eqRefl _))

/-- Exact original second-coordinate graph implies the literal
bounded source-decoding invariant. -/
theorem actualSecondLaw : Derives false
    (.imp (graph second (fun _ => v 14) (v 12)) (Has (v 14) (v 12))) :=
  secondBlockLaw

#print axioms actualSecondLaw
end Ground.Tuple.Edge.SecondGraph
