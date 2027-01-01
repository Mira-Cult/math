import OrdinalAnalysisAdaptersGroundReader436.RestrictedDistanceArithmetic
import L2Logic.RCA0NumberRenaming
/-! Composition of actual restricted PR graph readback at the exact
eqIf compiler frame. The component hypotheses are themselves literal
source proof transformations, not numerical semantic values. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
set_option linter.unusedSimpArgs false
namespace Ground.Tuple.Edge.EqIfGraph
open L2Logic.L2 L2Logic.RCA0 L2Logic.RCA0.Context LogicCommon.Hilbert
open L2Logic.ACA0.Context (graph graphFreeFresh compileScope)
open L2Logic.ACA0.PRWellFoundedness
open Aperture.Bridge Aperture.Code
open PALogic.Spec.PA (Term)
open Ground.Tuple.Edge.TraceArithmetic (assumeF obtainEx)
open Ground.Tuple.Edge.SubtractionGraph (minusSpec actualMinusLaw)
open Ground.Tuple.Edge.DistanceArithmetic (distanceZero distanceOfEqual)
variable {Γ : List Form}

def Low (H : Form) : Prop := ∀ x∈H.freeNumVars,x<12
def LowTerm (t : Term) : Prop := ∀ x∈t.vars,x<12

private theorem notLow {H : Form} (h : Low H) {x : Nat} (g : 12≤x) : x∉H.freeNumVars :=
  fun e => Nat.not_lt_of_ge g (h x e)

private theorem notLowTerm {t : Term} (h : LowTerm t) {x : Nat} (g : 12≤x) : x∉t.vars :=
  fun e => Nat.not_lt_of_ge g (h x e)

def Read (H : Form) (p : PR 2) (k : Nat) (t : Term) : Prop :=
  Derives false (.imp H (.imp (value p k) (.eq (v k) t)))

private def shift (d x : Nat) : Nat := if 12≤x then x+d else x
private theorem shiftInject (d : Nat) : Function.Injective (shift d) := by
  intro x y e
  by_cases a : 12≤x <;> by_cases b : 12≤y <;> simp [shift,a,b] at e <;> omega

theorem minusCongr {i b u i' b' : Term}
    (h : D Γ (minusSpec i b u)) (hi : D Γ (.eq i i')) (hb : D Γ (.eq b b')) :
    D Γ (minusSpec i' b' u) := by
  apply L2Logic.RCA0.Context.pair
  · apply assumeF
    intro z
    have old := mp (left (more _ h)) z
    exact mp (ltRwRight b' (congrSucc (more _ hi))) (mp (ltRwLeft (.succ i) (more _ hb)) old)
  · apply assumeF
    intro nz
    have old := mp (right (more _ h)) nz
    exact eqTrans (eqSymm (more _ hb)) (eqTrans old (congrAddLeft u (more _ hi)))

private def subBody (a b : PR 2) (x y out : Nat) :=
  Form.and (Form.and (value a x) (value b y)) (graph minus (pairTerms (v x) (v y)) (v out))

/-- The actual composition graph of subtraction, at arbitrary chosen
distinct fresh component and result variables. The three supplied
component proofs are literal object derivations. -/
theorem subExpanded {H : Form} {a b : PR 2} {A B : Term}
    (hH : Low H) (hA : LowTerm A) (hB : LowTerm B)
    {x y out : Nat} (hx : 12≤x) (hy : 12≤y) (_hxy : x≠y)
    (hxo : x≠out) (hyo : y≠out)
    (ra : Read H a x A) (rb : Read H b y B)
    (law : Derives false (.imp (graph minus (pairTerms (v x) (v y)) (v out))
      (minusSpec (v x) (v y) (v out)))) :
    Derives false (.imp H (.imp (.ex0 x (.ex0 y (subBody a b x y out)))
      (minusSpec A B (v out)))) := by
  let P := Form.ex0 x (.ex0 y (subBody a b x y out))
  let E := Form.ex0 y (subBody a b x y out)
  let goal := minusSpec A B (v out)
  have freshX : x∉goal.freeNumVars := by
    simp [goal,minusSpec,Form.and,Form.freeNumVars,Term.vars,
      notLowTerm hA hx,notLowTerm hB hx,hxo]
  have freshY : y∉goal.freeNumVars := by
    simp [goal,minusSpec,Form.and,Form.freeNumVars,Term.vars,
      notLowTerm hA hy,notLowTerm hB hy,hyo]
  change D [] (.imp H (.imp P goal))
  apply introImp
  apply introImp
  have pp : D [H,P] P := hyp (by simp)
  apply obtainEx pp _ freshX
  · intro _
    have ee : D ([H,P]++[E]) E := hyp (by simp)
    apply obtainEx ee _ freshY
    · intro _
      let Δ := [H,P,E,subBody a b x y out]
      have row : D Δ (subBody a b x y out) := hyp (by simp [Δ])
      have h : D Δ H := hyp (by simp [Δ])
      have ha : D Δ (.eq (v x) A) := mp (mp (lift ra) h) (left (left row))
      have hb : D Δ (.eq (v y) B) := mp (mp (lift rb) h) (right (left row))
      exact minusCongr (mp (lift law) (right row)) ha hb
    · simp [P,E,Form.ex0,Form.freeNumVars,notLow hH hy]
  · simp [P,Form.ex0,Form.freeNumVars,notLow hH hx]

private theorem minus21Law : Derives false
    (.imp (graph minus (pairTerms (v 22) (v 23)) (v 21))
      (minusSpec (v 22) (v 23) (v 21))) :=
  L2Logic.RCA0.Rename.derives (shift 9) (shiftInject 9) actualMinusLaw

private theorem minus22Law : Derives false
    (.imp (graph minus (pairTerms (v 23) (v 24)) (v 22))
      (minusSpec (v 23) (v 24) (v 22))) :=
  L2Logic.RCA0.Rename.derives (shift 10) (shiftInject 10) actualMinusLaw

theorem sub21 {H : Form} {a b : PR 2} {A B : Term}
    (hH : Low H) (hA : LowTerm A) (hB : LowTerm B)
    (ra : Read H a 22 A) (rb : Read H b 23 B) :
    Derives false (.imp H (.imp (value (sub b a) 21) (minusSpec A B (v 21)))) :=
  subExpanded hH hA hB (by decide) (by decide) (by decide) (by decide) (by decide) ra rb minus21Law

theorem sub22 {H : Form} {a b : PR 2} {A B : Term}
    (hH : Low H) (hA : LowTerm A) (hB : LowTerm B)
    (ra : Read H a 24 A) (rb : Read H b 23 B) :
    Derives false (.imp H (.imp (value (sub a b) 22) (minusSpec B A (v 22)))) :=
  subExpanded hH hB hA (by decide) (by decide) (by decide) (by decide) (by decide) rb ra minus22Law

private def distanceBody (a b : PR 2) :=
  Form.and (Form.and (value (sub b a) 21) (value (sub a b) 22))
    (graph plus (pairTerms (v 21) (v 22)) (v 20))

private theorem plus20Law : Derives false
    (.imp (graph plus (pairTerms (v 21) (v 22)) (v 20))
      (.eq (v 20) (.add (v 22) (v 21)))) :=
  L2Logic.RCA0.Rename.derives (shift 8) (shiftInject 8) TraceArithmetic.actualPlusLaw

/-- Actual distance graph at output 20, not an assumed abstract
equality test. Component expectations are independently derived
at the three literal argument frames. -/
theorem distance20 {H : Form} {a b : PR 2} {A B : Term}
    (hH : Low H) (hA : LowTerm A) (hB : LowTerm B)
    (ra22 : Read H a 22 A) (ra24 : Read H a 24 A) (rb23 : Read H b 23 B) :
    Derives false (.imp H (.imp (value (distance a b) 20)
      (.iff (.eq (v 20) .zero) (.eq A B)))) := by
  let P := Form.ex0 21 (.ex0 22 (distanceBody a b))
  let E := Form.ex0 22 (distanceBody a b)
  let Q := Form.iff (.eq (v 20) .zero) (.eq A B)
  have fresh21 : 21∉Q.freeNumVars := by
    simp [Q,Form.iff,Form.and,Form.freeNumVars,Term.vars,
      notLowTerm hA (by decide : 12≤21),notLowTerm hB (by decide : 12≤21)]
  have fresh22 : 22∉Q.freeNumVars := by
    simp [Q,Form.iff,Form.and,Form.freeNumVars,Term.vars,
      notLowTerm hA (by decide : 12≤22),notLowTerm hB (by decide : 12≤22)]
  change D [] (.imp H (.imp P Q))
  apply introImp
  apply introImp
  have pp : D [H,P] P := hyp (by simp)
  apply obtainEx pp _ fresh21
  · intro _
    have ee : D ([H,P]++[E]) E := hyp (by simp)
    apply obtainEx ee _ fresh22
    · intro _
      let Δ := [H,P,E,distanceBody a b]
      have h : D Δ H := hyp (by simp [Δ])
      have row : D Δ (distanceBody a b) := hyp (by simp [Δ])
      have ba := mp (mp (lift (sub21 hH hA hB ra22 rb23)) h) (left (left row))
      have ab := mp (mp (lift (sub22 hH hA hB ra24 rb23)) h) (right (left row))
      have sum := mp (lift plus20Law) (right row)
      apply iffIntro
      · apply assumeF
        intro z
        exact distanceZero (more _ ab) (more _ ba) (more _ sum) z
      · apply assumeF
        intro e
        exact distanceOfEqual (more _ ab) (more _ ba) (more _ sum) e
    · simp [P,E,Form.ex0,Form.freeNumVars,notLow hH (by decide : 12≤22)]
  · simp [P,Form.ex0,Form.freeNumVars,notLow hH (by decide : 12≤21)]

private def selectorArgs19 : Fin 3 → Term :=
  Fin.cases (v 20) (Fin.cases (v 21) (fun _ => v 22))
private def selectorGraph19 := graph SelectorGraph.selector selectorArgs19 (v 19)
private def selectorResult19 :=
  Form.or (.and (.eq (v 20) .zero) (.eq (v 19) (v 21)))
    (.and (.neg (.eq (v 20) .zero)) (.eq (v 19) (v 22)))
private theorem selector19Law : Derives false (.imp selectorGraph19 selectorResult19) :=
  L2Logic.RCA0.Rename.derives (shift 6) (shiftInject 6) SelectorGraph.actualSelectorLaw

private def eqBody (a b y z : PR 2) :=
  Form.and (Form.and (value (distance a b) 20) (Form.and (value y 21) (value z 22))) selectorGraph19

def EqIfSpec (A B Y Z : Term) : Form :=
  .or (.and (.eq A B) (.eq (v 19) Y))
    (.and (.neg (.eq A B)) (.eq (v 19) Z))

/-- Literal eqIf graph readback for fixed original compiler frame.
Every component value hypothesis is a literal derivation at the
specified graph output variable. -/
theorem eqIf19 {H : Form} {a b y z : PR 2} {A B Y Z : Term}
    (hH : Low H) (hA : LowTerm A) (hB : LowTerm B) (hY : LowTerm Y) (hZ : LowTerm Z)
    (ra22 : Read H a 22 A) (ra24 : Read H a 24 A) (rb23 : Read H b 23 B)
    (ry21 : Read H y 21 Y) (rz22 : Read H z 22 Z) :
    Derives false (.imp H (.imp (value (eqIf a b y z) 19) (EqIfSpec A B Y Z))) := by
  let P := Form.ex0 20 (.ex0 21 (.ex0 22 (eqBody a b y z)))
  let E := Form.ex0 21 (.ex0 22 (eqBody a b y z))
  let F := Form.ex0 22 (eqBody a b y z)
  let Q := EqIfSpec A B Y Z
  have qFresh (k : Nat) (h : 20≤k) : k∉Q.freeNumVars := by
    have lo : 12≤k := by omega
    have ne : k≠19 := by omega
    simp [Q,EqIfSpec,Form.or,Form.and,Form.freeNumVars,Term.vars,ne,
      notLowTerm hA lo,notLowTerm hB lo,notLowTerm hY lo,notLowTerm hZ lo]
  change D [] (.imp H (.imp P Q))
  apply introImp
  apply introImp
  have pp : D [H,P] P := hyp (by simp)
  apply obtainEx pp _ (qFresh 20 (by decide))
  · intro _
    have ee : D ([H,P]++[E]) E := hyp (by simp)
    apply obtainEx ee _ (qFresh 21 (by decide))
    · intro _
      have ff : D ([H,P]++[E,F]) F := hyp (by simp)
      apply obtainEx ff _ (qFresh 22 (by decide))
      · intro _
        let Δ := [H,P,E,F,eqBody a b y z]
        have h : D Δ H := hyp (by simp [Δ])
        have row : D Δ (eqBody a b y z) := hyp (by simp [Δ])
        have dd := mp (mp (lift (distance20 hH hA hB ra22 ra24 rb23)) h) (left (left row))
        have yes := mp (mp (lift ry21) h) (left (right (left row)))
        have no := mp (mp (lift rz22) h) (right (right (left row)))
        have sel := mp (lift selector19Law) (right row)
        refine mp ((under _).or_elim (assumeF ?_) (assumeF ?_)) sel
        · intro e
          exact (under _).or_inl (pair
            (mp ((under _).iff_mp (more _ dd)) (left e))
            (eqTrans (right e) (more _ yes)))
        · intro e
          have nz := mp ((under _).contrapos ((under _).iff_mpr (more _ dd))) (left e)
          exact (under _).or_inr (pair nz (eqTrans (right e) (more _ no)))
      · simp [P,E,F,Form.ex0,Form.freeNumVars,notLow hH (by decide : 12≤22)]
    · simp [P,E,Form.ex0,Form.freeNumVars,notLow hH (by decide : 12≤21)]
  · simp [P,Form.ex0,Form.freeNumVars,notLow hH (by decide : 12≤20)]

#print axioms subExpanded
#print axioms distance20
#print axioms eqIf19
end Ground.Tuple.Edge.EqIfGraph
