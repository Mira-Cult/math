import OrdinalAnalysisAdaptersGroundReader436.RestrictedTraceArithmetic
/-! Exact object-level predecessor and selector graph readback in the
restricted source calculus. These cases need only the initial or last
beta slot, not an unrestricted induction axiom. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Ground.Tuple.Edge.SelectorGraph
open L2Logic.L2 L2Logic.RCA0 L2Logic.RCA0.Context LogicCommon.Hilbert
open L2Logic.ACA0.Context (graph)
open L2Logic.ACA0.PRWellFoundedness
open Aperture.Bridge Aperture.Code
open PALogic.Spec.PA (Term)
open Ground.Tuple.Edge.TraceArithmetic (assumeF obtainEx safe replace uniqueGeneral lastSlotGeneral natSplit)

def predBlock := block 15 (v 14) (v 12) (.eq .zero (v 18)) (.eq (v 17) (v 19))
def predResult :=
  Form.or (.and (.eq (v 14) .zero) (.eq (v 12) .zero))
    (.eq (v 14) (.succ (v 12)))

theorem predBlockLaw : D [] (.imp predBlock predResult) := by
  apply assumeF
  intro d
  apply obtainEx d (by decide) (by decide)
  intro ex
  apply obtainEx ex (by decide) (by decide)
  intro body
  have last : D _ (slot 15 (v 14) (v 12)) :=
    lastSlotGeneral (right (right body)) (by decide) (by decide) (by decide)
  apply natSplit (t:=v 14) 3 (by decide)
  · intro z
    have hit : D _ (slot 15 .zero (v 12)) :=
      replace z (slot 15 (v 99) (v 12)) (safe rfl) (safe rfl) (more _ last)
    apply obtainEx (more (.eq (v 14) .zero) (left body)) (by decide) (by decide)
    intro init
    have eq := eqTrans (right init) (uniqueGeneral (left init) (more _ hit) (by decide))
    exact (under _).or_inl (pair (more _ z) (eqSymm eq))
  · intro e
    have hit : D _ (slot 15 (.succ (v 3)) (v 12)) :=
      replace e (slot 15 (v 99) (v 12)) (safe rfl) (safe rfl) (more _ last)
    have step := all0Elim (more (.eq (v 14) (.succ (v 3))) (left (right body))) (v 3) (safe rfl)
    have less := mp (ltRwRight (v 3) (eqSymm e)) (ltSuccFromEq (eqRefl _))
    apply obtainEx (mp step less) (by decide) (by decide)
    intro ex'
    apply obtainEx ex' (by decide) (by decide)
    intro row
    have same := uniqueGeneral (left (right row)) (more _ (more _ hit)) (by decide)
    have eq := eqTrans (right (right row)) same
    exact (under _).or_inr (eqTrans (more _ (more _ e)) (congrSucc eq))

/-- Exact predecessor PR program: the zero and successor alternatives
are both proved, unlike a positivity-only implication. -/
theorem actualPredLaw : Derives false
    (.imp (graph pred (fun _ => v 14) (v 12)) predResult) := predBlockLaw

def selector : PR 3 := .recN (.proj (0 : Fin 2)) (.proj 3)
def selectorArgs : Fin 3 → Term := Fin.cases (v 14) (Fin.cases (v 15) (fun _ => v 16))
def selectorBlock := block 17 (v 14) (v 13) (.eq (v 15) (v 20)) (.eq (v 16) (v 21))
def selectorResult :=
  Form.or (.and (.eq (v 14) .zero) (.eq (v 13) (v 15)))
    (.and (.neg (.eq (v 14) .zero)) (.eq (v 13) (v 16)))

theorem selectorBlockLaw : D [] (.imp selectorBlock selectorResult) := by
  apply assumeF
  intro d
  apply obtainEx d (by decide) (by decide)
  intro ex
  apply obtainEx ex (by decide) (by decide)
  intro body
  have last : D _ (slot 17 (v 14) (v 13)) :=
    lastSlotGeneral (right (right body)) (by decide) (by decide) (by decide)
  apply natSplit (t:=v 14) 3 (by decide)
  · intro z
    have hit : D _ (slot 17 .zero (v 13)) :=
      replace z (slot 17 (v 99) (v 13)) (safe rfl) (safe rfl) (more _ last)
    apply obtainEx (more (.eq (v 14) .zero) (left body)) (by decide) (by decide)
    intro init
    have eq := eqTrans (right init) (uniqueGeneral (left init) (more _ hit) (by decide))
    exact (under _).or_inl (pair (more _ z) (eqSymm eq))
  · intro e
    have hit : D _ (slot 17 (.succ (v 3)) (v 13)) :=
      replace e (slot 17 (v 99) (v 13)) (safe rfl) (safe rfl) (more _ last)
    have step := all0Elim (more (.eq (v 14) (.succ (v 3))) (left (right body))) (v 3) (safe rfl)
    have less := mp (ltRwRight (v 3) (eqSymm e)) (ltSuccFromEq (eqRefl _))
    apply obtainEx (mp step less) (by decide) (by decide)
    intro ex'
    apply obtainEx ex' (by decide) (by decide)
    intro row
    have same := uniqueGeneral (left (right row)) (more _ (more _ hit)) (by decide)
    have eq := eqTrans (right (right row)) same
    exact (under _).or_inr (pair
      (replace (eqSymm (more _ (more _ e))) (.neg (.eq (v 99) .zero))
        (safe rfl) (safe rfl) (lift (.ax (.pa1 (v 3)) trivial trivial))) (eqSymm eq))

/-- Actual chooseZero selector program, with both branches and exact
output variables exposed. -/
theorem actualSelectorLaw : Derives false
    (.imp (graph selector selectorArgs (v 13)) selectorResult) :=
  selectorBlockLaw

#print axioms actualPredLaw
#print axioms actualSelectorLaw
end Ground.Tuple.Edge.SelectorGraph
