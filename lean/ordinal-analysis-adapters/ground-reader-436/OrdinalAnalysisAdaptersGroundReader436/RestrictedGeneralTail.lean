import L2Logic.RCA0NumberRenaming
import PALogic.PRPositiveComposition
import PALogic.PRStableSubstitution
import OrdinalAnalysisAdaptersGroundReader436.RestrictedTupleContinuation
import OrdinalAnalysisAdaptersGroundReader436.RestrictedTraceArithmetic
import L2Logic.PAEmbedding

/-! Uniform exact continuation graph readback at every tuple dimension,
with a checked literal output substitution rather than host equality. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
set_option linter.unusedSimpArgs false
namespace Ground.Tuple.Edge
open L2Logic.L2 L2Logic.RCA0 L2Logic.RCA0.Context LogicCommon.Hilbert
open L2Logic.ACA0.Context (graph graphFreeFresh compileScope substNumSelf)
open L2Logic.ACA0.PRWellFoundedness
open Aperture.Bridge Aperture.Code
open PALogic.Spec.PA (Term)
open PALogic.PRRepresentation (PositiveComp)

private theorem posOne {n : Nat} {p : PR 1} {q : PR n}
    (a : PositiveComp p) (b : PositiveComp q) : PositiveComp (one p q) :=
  ⟨by decide,a,fun _=>b⟩
private theorem posTwo {n : Nat} {p : PR 2} {q r : PR n}
    (a : PositiveComp p) (b : PositiveComp q) (c : PositiveComp r) : PositiveComp (two p q r) :=
  ⟨by decide,a,fun i=>Fin.cases b (fun _=>c) i⟩
private theorem posInc {n : Nat} {p : PR n} (h : PositiveComp p) : PositiveComp (inc p) :=
  posOne trivial h
private theorem posPlus : PositiveComp plus := ⟨trivial,posInc trivial⟩
private theorem posPred : PositiveComp pred := ⟨trivial,trivial⟩
private theorem posMinus : PositiveComp minus := ⟨trivial,posOne posPred trivial⟩
private theorem posAdd {n : Nat} {a b : PR n} (ha : PositiveComp a) (hb : PositiveComp b) :
    PositiveComp (add a b) := posTwo posPlus hb ha
private theorem posSub {n : Nat} {a b : PR n} (ha : PositiveComp a) (hb : PositiveComp b) :
    PositiveComp (sub a b) := posTwo posMinus hb ha
private theorem posChoose {n : Nat} {a b c : PR n} (ha : PositiveComp a) (hb : PositiveComp b)
    (hc : PositiveComp c) : PositiveComp (chooseZero a b c) :=
  ⟨by decide,⟨trivial,trivial⟩,fun i=>Fin.cases ha (fun j=>Fin.cases hb (fun _=>hc) j) i⟩
private theorem posEq {n : Nat} {a b c d : PR n} (ha : PositiveComp a) (hb : PositiveComp b)
    (hc : PositiveComp c) (hd : PositiveComp d) : PositiveComp (eqIf a b c d) :=
  posChoose (posAdd (posSub ha hb) (posSub hb ha)) hc hd
private theorem posLt {n : Nat} {a b c d : PR n} (ha : PositiveComp a) (hb : PositiveComp b)
    (hc : PositiveComp c) (hd : PositiveComp d) : PositiveComp (ltIf a b c d) :=
  posChoose (posSub hb ha) hd hc
private theorem posTriangle : PositiveComp triangle := ⟨trivial,posInc (posAdd trivial trivial)⟩
private theorem posSecond : PositiveComp second :=
  ⟨trivial,posEq (posOne posTriangle (posInc trivial)) (posInc trivial) trivial (posInc trivial)⟩
private theorem posFirst : PositiveComp Aperture.Code.first :=
  ⟨trivial,posChoose (posOne posSecond (posInc trivial))
    (posInc (posOne posSecond trivial)) (posOne posPred trivial)⟩

theorem predicatePositive (n : Nat) : PositiveComp (predicate n) := by
  induction n with
  | zero => exact posLt trivial trivial (posInc trivial) trivial
  | succ n ih =>
    exact posLt (posOne posFirst trivial) (posOne posFirst trivial) (posInc trivial)
      (posEq (posOne posFirst trivial) (posOne posFirst trivial)
        (posTwo ih (posOne posSecond trivial) (posOne posSecond trivial)) trivial)

private def raw (p : PR 2) := graph p (pairTerms (v 16) (v 17)) (v 15)
private def good (p : PR 2) := graph p (pairTerms (v 16) (v 17)) (.num 1)
private def body (p : PR 2) := Form.and (Form.and (value lastY 16) (value lastX 17)) (raw p)

private theorem safeSelf (x : Nat) (f : Form) : SafeSubst0 x (.var x) f := by
  induction f <;> simp_all [SafeSubst0,Term.vars]
  exact Classical.em _
private theorem safeClosed {t : Term} (closed : t.vars=[]) (x : Nat) (f : Form) :
    SafeSubst0 x t f := by
  induction f <;> simp_all [SafeSubst0,Term.vars]

private theorem outputSubst (p : PR 2) (hp : PositiveComp p) :
    (raw p).subst0 15 (.num 1) = good p := by
  unfold raw good graph
  rw [← L2Logic.ofPA_subst0,PALogic.PRRepresentation.compileSubstBelow p hp _ _ _ _ (by decide) (by decide) (by decide)]
  have args : (fun i => (pairTerms (v 16) (v 17) i).subst 15 (.num 1)) = pairTerms (v 16) (v 17) := by
    funext i
    have cases : i=0 ∨ i=1 := by omega
    rcases cases with rfl|rfl <;> rfl
  rw [args]
  rfl

theorem substituteOutput (p : PR 2) (hp : PositiveComp p) :
    Derives false (.imp (.eq (v 15) (.num 1)) (.imp (raw p) (good p))) := by
  have h : Derives false (.imp (.eq (v 15) (.num 1))
      (.imp ((raw p).subst0 15 (v 15)) ((raw p).subst0 15 (.num 1)))) :=
    .ax (.eqSubst 15 (v 15) (.num 1) (raw p)) ⟨safeSelf _ _,safeClosed (by decide) _ _⟩ trivial
  rwa [substNumSelf,outputSubst p hp] at h

def tailRelation (p : PR 2) := Form.ex0 16 (.ex0 17
  (.and (.and (value lastY 16) (value lastX 17)) (good p)))

private theorem freshRaw (p : PR 2) {x : Nat}
    (h16 : x≠16) (h17 : x≠17) (h15 : x≠15) : x∉(raw p).freeNumVars := by
  apply graphFreeFresh (compileScope p)
  · intro i
    have cases : i=0 ∨ i=1 := by omega
    rcases cases with rfl|rfl
    · change x∉(v 16).vars; simpa [Term.vars,v] using h16
    · change x∉(v 17).vars; simpa [Term.vars,v] using h17
  · simp [Term.vars,v,h15]
private theorem freshGood (p : PR 2) {x : Nat}
    (h16 : x≠16) (h17 : x≠17) : x∉(good p).freeNumVars := by
  apply graphFreeFresh (compileScope p)
  · intro i
    have cases : i=0 ∨ i=1 := by omega
    rcases cases with rfl|rfl
    · change x∉(v 16).vars; simpa [Term.vars,v] using h16
    · change x∉(v 17).vars; simpa [Term.vars,v] using h17
  · simp [Term.vars,Term.num]

/-- The true continuation graph exposes the two literal decoded
coordinates and the true underlying relation, uniformly in p. -/
theorem generalContinuation (p : PR 2) (hp : PositiveComp p) :
    Derives false (.imp (returns (tails p) 15 (.num 1)) (tailRelation p)) := by
  let A := returns (tails p) 15 (.num 1)
  let B := Form.and (value (tails p) 15) (.eq (v 15) (.num 1))
  let C := Form.ex0 17 (body p)
  let Q := tailRelation p
  have eq : value (tails p) 15 = .ex0 16 C := by
    have args : (fun i : Fin 2=>Term.var (16+i.val))=pairTerms (v 16) (v 17) := by
      funext i
      have cases : i=0 ∨ i=1 := by omega
      rcases cases with rfl|rfl <;> rfl
    unfold value tails two graph
    simp only [PALogic.PRRepresentation.compile,PALogic.PRRepresentation.compSyntax]
    change ofPA (PALogic.PRRepresentation.quantify 16 2 (.and _ (PALogic.PRRepresentation.compile p (fun i=>Term.var (16+i.val)) (v 15)))) = _
    rw [args]
    rfl
  have q15 : 15∉Q.freeNumVars := by
    simp [Q,tailRelation,Form.ex0,Form.and,Form.freeNumVars,freshGood p (by decide : 15≠16) (by decide : 15≠17),
      show 15∉(value lastY 16).freeNumVars from by decide,
      show 15∉(value lastX 17).freeNumVars from by decide]
  change D [] (.imp A Q)
  apply TraceArithmetic.assumeF
  intro d
  apply TraceArithmetic.obtainEx d (by simp [A,returns,Form.ex0,Form.freeNumVars]) q15
  intro row
  have actual : D [A,B] (.ex0 16 C) := Eq.mp (congrArg (D [A,B]) eq) (left row)
  apply TraceArithmetic.obtainEx actual _ (by simp [Q,tailRelation,Form.ex0,Form.freeNumVars])
  · intro e
    apply TraceArithmetic.obtainEx e _ (by simp [Q,tailRelation,Form.ex0,Form.freeNumVars])
    · intro r
      have z := mp (mp (lift (substituteOutput p hp)) (more _ (more _ (right row)))) (right r)
      exact ex0Self 16 (ex0Self 17 (pair (left r) z))
    · simp [A,B,C,returns,eq,Form.ex0,Form.and,Form.freeNumVars,Term.vars,v,Term.num]
  · simp [A,B,returns,eq,Form.ex0,Form.and,Form.freeNumVars,Term.vars,v,Term.num]

theorem predicateContinuation (n : Nat) :
    Derives false (.imp (returns (tails (predicate n)) 15 (.num 1))
      (tailRelation (predicate n))) := generalContinuation _ (predicatePositive n)

#print axioms predicatePositive
#print axioms predicateContinuation
end Ground.Tuple.Edge
