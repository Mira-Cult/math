import OrdinalAnalysisAdaptersGroundReader436.RestrictedTraceArithmetic
import OrdinalAnalysisAdaptersGroundReader436.RestrictedPairUnique
import L2Logic.RCA0NumberRenaming
/-! Literal primitive-recursive triangular-number graph correctness in
the restricted source calculus. The nested plus proof is the verified
actual graph theorem at its new compiler variable frame. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
namespace Ground.Tuple.Edge.TriangleGraph
open L2Logic.L2 L2Logic.RCA0 L2Logic.RCA0.Context LogicCommon.Hilbert
open L2Logic.ACA0.Context (graph)
open L2Logic.ACA0.PRWellFoundedness
open Aperture.Code
open PALogic.Spec.PA (Term)
open Ground.Tuple.Edge.TraceArithmetic (safe obtainEx assumeF unique slotIntro modulus residue lastSlotAt actualPlusLaw)
variable {Γ : List Form}

private def shift8 (x : Nat) : Nat := if 12≤x then x+8 else x
private theorem shift8Inject : Function.Injective shift8 := by
  intro x y h
  by_cases a : 12≤x <;> by_cases b : 12≤y <;> simp [shift8,a,b] at h <;> omega

private def plusGraph := graph plus (pairTerms (v 21) (v 22)) (v 20)
private theorem shiftedPlus :
    Derives false (.imp plusGraph (.eq (v 20) (.add (v 22) (v 21)))) :=
  L2Logic.RCA0.Rename.derives shift8 shift8Inject actualPlusLaw

private def addAt := Form.ex0 21 (.ex0 22 (.and
  (.and (.eq (v 17) (v 21)) (.eq (v 18) (v 22))) plusGraph))

def triStep := Form.ex0 20 (.and addAt (.eq (.succ (v 20)) (v 19)))
def triInitial := beginAt 15 (.eq .zero (v 18))
def triMoves := advance 15 (v 14) triStep
def triBlock := block 15 (v 14) (v 12) (.eq .zero (v 18)) triStep

private theorem stepLaw :
    D [] (.imp triStep (.eq (.succ (.add (v 18) (v 17))) (v 19))) := by
  apply assumeF
  intro d
  apply obtainEx d (by decide) (by decide)
  intro outer
  apply obtainEx (left outer) (by decide) (by decide)
  intro inner
  apply obtainEx inner (by decide) (by decide)
  intro row
  have sum := mp (lift shiftedPlus) (right row)
  have swap := congrAdd (eqSymm (right (left row))) (eqSymm (left (left row)))
  have eq := eqTrans sum swap
  exact eqTrans (congrSucc (eqSymm eq)) (more _ (more _ (right outer)))

private theorem stepAtFour :
    D [] (.imp (triStep.subst0 17 (v 4)) (.eq (.succ (.add (v 18) (v 4))) (v 19))) :=
  all0Elim (lift (Derives.gen0 17 stepLaw)) (v 4) (safe rfl)

private def inside (i : Term) := Form.lt i (.succ (v 14))
private def invariant (i : Term) :=
  Form.all0 6 (.imp (.lt (v 6) (modulus i))
    (.all0 7 (.imp (.lt (v 7) (.succ (v 15)))
      (.imp (residue i (v 6) (v 7)) (.imp (inside i) (triangleFormula i (v 6)))))))

private def readsAt (i u : Term) := Form.imp (invariant i)
  (.imp (slot 15 i u) (.imp (inside i) (triangleFormula i u)))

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

private theorem start : D [] (.imp triInitial (invariant .zero)) := by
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
  exact triangleBase (more _ done)

private theorem strongStep
    (step : D Γ (triStep.subst0 17 (v 4))) (current : D Γ (triangleFormula (v 4) (v 18)))
    (tr : D Γ (slot 15 (.succ (v 4)) (v 19)))
    (next : D Γ (slot 15 (.succ (v 4)) (v 6))) :
    D Γ (triangleFormula (.succ (v 4)) (v 6)) := by
  have same := unique tr next (by decide)
  exact triangleAdvance current (eqTrans (mp (lift stepAtFour) step) same)

private theorem transition : D [] (.imp triMoves (.imp (invariant (v 4)) (invariant (.succ (v 4))))) := by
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

private theorem inductionLaw : D [] (.imp triInitial (.imp triMoves (invariant (v 14)))) := by
  apply assumeF
  intro init
  apply assumeF
  intro mov
  have res := ind (p:=invariant (v 4)) (x:=4) ((sigmaExact _).mp rfl)
    (safe rfl) (safe rfl) (more triMoves (mp (lift start) init))
    (mp (more _ (mp (lift transition) mov)) (hyp (by simp))) (by decide)
  exact all0Elim res (v 14) (safe rfl)

theorem triangleBlockLaw : D [] (.imp triBlock (triangleFormula (v 14) (v 12))) := by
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

/-- Exact original triangle program graph implies the internal doubled
polynomial equation, in RCA₀ (and therefore in WKL₀). -/
theorem actualTriangleLaw : Derives false
    (.imp (graph triangle (fun _ => v 14) (v 12)) (triangleFormula (v 14) (v 12))) :=
  triangleBlockLaw

#print axioms actualTriangleLaw
end Ground.Tuple.Edge.TriangleGraph
