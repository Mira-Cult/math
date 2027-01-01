import OrdinalAnalysisAdaptersGroundReader436.RestrictedEqIfGraph
/-! Actual distance comparator at the tuple editor's literal output
variable. The component subtraction law is reused, not reproved. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
set_option linter.unusedSimpArgs false
namespace Ground.Tuple.Edge.DistanceAt14
open L2Logic.L2 L2Logic.RCA0 L2Logic.RCA0.Context LogicCommon.Hilbert
open L2Logic.ACA0.Context (graph)
open L2Logic.ACA0.PRWellFoundedness
open Aperture.Bridge Aperture.Code
open PALogic.Spec.PA (Term)
open TraceArithmetic (assumeF obtainEx)
open EqIfGraph (Low LowTerm Read subExpanded)
open SubtractionGraph (minusSpec actualMinusLaw)
open DistanceArithmetic (distanceZero distanceOfEqual)
private theorem notLow {H : Form} (h : Low H) {x : Nat} (g : 12≤x) : x∉H.freeNumVars :=
  fun e => Nat.not_lt_of_ge g (h x e)
private theorem notLowTerm {t : Term} (h : LowTerm t) {x : Nat} (g : 12≤x) : x∉t.vars :=
  fun e => Nat.not_lt_of_ge g (h x e)
private def shift (d x : Nat) : Nat := if 12≤x then x+d else x
private theorem shiftInject (d : Nat) : Function.Injective (shift d) := by
  intro x y e
  by_cases a : 12≤x <;> by_cases b : 12≤y <;> simp [shift,a,b] at e <;> omega
private theorem minus15Law : Derives false
    (.imp (graph minus (pairTerms (v 16) (v 17)) (v 15))
      (minusSpec (v 16) (v 17) (v 15))) :=
  L2Logic.RCA0.Rename.derives (shift 3) (shiftInject 3) actualMinusLaw

private theorem minus16Law : Derives false
    (.imp (graph minus (pairTerms (v 17) (v 18)) (v 16))
      (minusSpec (v 17) (v 18) (v 16))) :=
  L2Logic.RCA0.Rename.derives (shift 4) (shiftInject 4) actualMinusLaw

theorem sub15 {H : Form} {a b : PR 2} {A B : Term}
    (hH : Low H) (hA : LowTerm A) (hB : LowTerm B)
    (ra : Read H a 16 A) (rb : Read H b 17 B) :
    Derives false (.imp H (.imp (value (sub b a) 15) (minusSpec A B (v 15)))) :=
  subExpanded hH hA hB (by decide) (by decide) (by decide) (by decide) (by decide) ra rb minus15Law

theorem sub16 {H : Form} {a b : PR 2} {A B : Term}
    (hH : Low H) (hA : LowTerm A) (hB : LowTerm B)
    (ra : Read H a 18 A) (rb : Read H b 17 B) :
    Derives false (.imp H (.imp (value (sub a b) 16) (minusSpec B A (v 16)))) :=
  subExpanded hH hB hA (by decide) (by decide) (by decide) (by decide) (by decide) rb ra minus16Law

private def distanceBody (a b : PR 2) :=
  Form.and (Form.and (value (sub b a) 15) (value (sub a b) 16))
    (graph plus (pairTerms (v 15) (v 16)) (v 14))

private theorem plus14Law : Derives false
    (.imp (graph plus (pairTerms (v 15) (v 16)) (v 14))
      (.eq (v 14) (.add (v 16) (v 15)))) :=
  L2Logic.RCA0.Rename.derives (shift 2) (shiftInject 2) TraceArithmetic.actualPlusLaw

/-- Actual distance graph at output 14, not an assumed abstract
equality test. Component expectations are independently derived
at the three literal argument frames. -/
theorem distance14 {H : Form} {a b : PR 2} {A B : Term}
    (hH : Low H) (hA : LowTerm A) (hB : LowTerm B)
    (ra16 : Read H a 16 A) (ra18 : Read H a 18 A) (rb17 : Read H b 17 B) :
    Derives false (.imp H (.imp (value (distance a b) 14)
      (.iff (.eq (v 14) .zero) (.eq A B)))) := by
  let P := Form.ex0 15 (.ex0 16 (distanceBody a b))
  let E := Form.ex0 16 (distanceBody a b)
  let Q := Form.iff (.eq (v 14) .zero) (.eq A B)
  have fresh15 : 15∉Q.freeNumVars := by
    simp [Q,Form.iff,Form.and,Form.freeNumVars,Term.vars,
      notLowTerm hA (by decide : 12≤15),notLowTerm hB (by decide : 12≤15)]
  have fresh16 : 16∉Q.freeNumVars := by
    simp [Q,Form.iff,Form.and,Form.freeNumVars,Term.vars,
      notLowTerm hA (by decide : 12≤16),notLowTerm hB (by decide : 12≤16)]
  change D [] (.imp H (.imp P Q))
  apply introImp
  apply introImp
  have pp : D [H,P] P := hyp (by simp)
  apply obtainEx pp _ fresh15
  · intro _
    have ee : D ([H,P]++[E]) E := hyp (by simp)
    apply obtainEx ee _ fresh16
    · intro _
      let Δ := [H,P,E,distanceBody a b]
      have h : D Δ H := hyp (by simp [Δ])
      have row : D Δ (distanceBody a b) := hyp (by simp [Δ])
      have ba := mp (mp (lift (sub15 hH hA hB ra16 rb17)) h) (left (left row))
      have ab := mp (mp (lift (sub16 hH hA hB ra18 rb17)) h) (right (left row))
      have sum := mp (lift plus14Law) (right row)
      apply iffIntro
      · apply assumeF
        intro z
        exact distanceZero (more _ ab) (more _ ba) (more _ sum) z
      · apply assumeF
        intro e
        exact distanceOfEqual (more _ ab) (more _ ba) (more _ sum) e
    · simp [P,E,Form.ex0,Form.freeNumVars,notLow hH (by decide : 12≤16)]
  · simp [P,Form.ex0,Form.freeNumVars,notLow hH (by decide : 12≤15)]

#print axioms distance14
end Ground.Tuple.Edge.DistanceAt14
