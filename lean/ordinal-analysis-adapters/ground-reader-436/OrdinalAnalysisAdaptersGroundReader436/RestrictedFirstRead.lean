import L2Logic.RCA0NumberRenaming
import PALogic.PRStableSubstitution
import OrdinalAnalysisAdaptersGroundReader436.RestrictedFirstGraph
import L2Logic.PRCompilerRenaming
import L2Logic.PRCompilerShift
import PALogic.PRPositiveComposition
import OrdinalAnalysisAdaptersGroundReader436.RestrictedTupleContinuation
/-! Actual new and old first-coordinate reads from the real first
primitive-recursion graph. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
namespace Ground.Tuple.Edge
open L2Logic.L2 L2Logic.RCA0 L2Logic.RCA0.Context LogicCommon.Hilbert
open L2Logic.ACA0.Context (graph graphFreeFresh compileScope)
open L2Logic.ACA0.PRWellFoundedness
open L2Logic.CodedOmega (pairFormula)
open Aperture.Bridge Aperture.Code
open PALogic.Spec.PA (Term)
open TraceArithmetic (assumeF obtainEx safe)
open FirstInvariant (Has unpack)

private def firstFrame (x : Nat) := if x=12 then 13 else if x=13 then 12 else x
private theorem firstFrameInject : Function.Injective firstFrame := by
  intro x y h
  by_cases a : x=12 <;> by_cases b : x=13 <;> by_cases c : y=12 <;> by_cases d : y=13 <;>
    simp [firstFrame,a,b,c,d] at h <;> omega
private theorem firstPositive : PALogic.PRRepresentation.PositiveComp Aperture.Code.first :=
  (PALogic.PRRepresentation.positiveCheckExact _).mp (by decide)
private theorem low (x : Nat) (h : x<14) : firstFrame x<14 := by
  by_cases a : x=12 <;> by_cases b : x=13 <;> simp [firstFrame,a,b] at * ; omega
private theorem high (x : Nat) (h : 14≤x) : firstFrame x=x := by
  simp [firstFrame,show x≠12 from by omega,show x≠13 from by omega]
private theorem graphEq : L2Logic.NumberRenaming.form firstFrame
    (graph Aperture.Code.first (fun _=>v 14) (v 12)) =
    graph Aperture.Code.first (fun _=>v 14) (v 13) := by
  unfold graph
  rw [PALogic.PRRepresentation.ofPARename,
    PALogic.PRRepresentation.compileRenameAbove _ firstPositive _ _ 14 firstFrame
      low high (by decide) (by decide) (by decide)]
  rfl
private theorem firstGraph : Derives false
    (.imp (graph Aperture.Code.first (fun _=>v 14) (v 13)) (Has (v 14) (v 13))) := by
  have h := L2Logic.RCA0.Rename.derives firstFrame firstFrameInject FirstGraph.actualFirstLaw
  change Derives false (L2Logic.NumberRenaming.form firstFrame (.imp
    (graph Aperture.Code.first (fun _=>v 14) (v 12)) (Has (v 14) (v 12)))) at h
  simp only [L2Logic.NumberRenaming.form,graphEq] at h
  exact h

private theorem valFresh (p : PR 2) (k x : Nat) (a : x≠1) (b : x≠2) (c : x≠k) :
    x∉(value p k).freeNumVars := by
  apply graphFreeFresh (compileScope p)
  · intro i
    have e : i=0 ∨ i=1 := by omega
    rcases e with rfl|rfl
    · change x∉(v 2).vars; simpa [Term.vars,v] using b
    · change x∉(v 1).vars; simpa [Term.vars,v] using a
  · simpa [Term.vars,v] using c
private theorem unaryFresh (p : PR 1) (i k x : Nat) (a : x≠i) (b : x≠k) :
    x∉(graph p (fun _=>v i) (v k)).freeNumVars := by
  apply graphFreeFresh (compileScope p)
  · intro j
    simpa [Term.vars,v] using a
  · simpa [Term.vars,v] using b

private def Ybody := Form.and (.eq (v 2) (v 14)) (graph Aperture.Code.first (fun _=>v 14) (v 13))
private theorem Yeq : value leadY 13 = .ex0 14 Ybody := by
  have args : (fun i : Fin 1=>Term.var (14+i.val))=(fun _=>v 14) := by
    funext i
    have z : i=0 := by omega
    subst i
    rfl
  unfold value leadY one graph
  simp only [PALogic.PRRepresentation.compile,PALogic.PRRepresentation.compSyntax]
  change ofPA (PALogic.PRRepresentation.quantify 14 1
    (.and _ (PALogic.PRRepresentation.compile Aperture.Code.first (fun i=>Term.var (14+i.val)) (v 13)))) = _
  rw [args]
  rfl

theorem actualFirstY : Derives false (.imp (value leadY 13)
    (.ex0 10 (pairFormula (v 13) (v 10) (v 2)))) := by
  change D [] _
  apply assumeF
  intro d
  let A := value leadY 13
  have re : D [A] (.ex0 14 Ybody) := Eq.mp (congrArg (D [A]) Yeq) d
  apply obtainEx re (by simpa [A] using valFresh leadY 13 14 (by decide) (by decide) (by decide)) (by decide)
  intro row
  have h := mp (lift firstGraph) (right row)
  have read := TraceArithmetic.replace (eqSymm (left row)) (Has (v 99) (v 13))
    (safe rfl) (safe rfl) h
  apply obtainEx (unpack read)
    (by simp [A,Ybody,Form.and,Form.freeNumVars,Term.vars,v,
      valFresh leadY 13 8 (by decide) (by decide) (by decide),
      unaryFresh Aperture.Code.first 14 13 8 (by decide) (by decide)]) (by decide)
  intro e
  exact ex0Intro (s:=v 8) (safe rfl) (right e)

private def xFrame (x : Nat) := if x=1 then 2 else if x=2 then 1 else if 13≤x then x+1 else x
private theorem xFrameInject : Function.Injective xFrame := by
  intro x y e
  by_cases hx : x=1 <;> by_cases hy : y=1 <;>
    by_cases hx2 : x=2 <;> by_cases hy2 : y=2 <;>
    by_cases hxl : 13≤x <;> by_cases hyl : 13≤y <;>
    simp [xFrame,hx,hy,hx2,hy2,hxl,hyl] at e <;> omega
private theorem xLow (x : Nat) (h : x<13) : xFrame x<13+1 := by
  by_cases a:x=1 <;> by_cases b:x=2 <;> simp [xFrame,a,b,show ¬13≤x from by omega] at *; omega
private theorem xHigh (x : Nat) (h : 13≤x) : xFrame x=x+1 := by
  simp [xFrame,show x≠1 from by omega,show x≠2 from by omega,h]
private theorem xGraphEq : L2Logic.NumberRenaming.form xFrame (value leadY 13) = value leadX 14 := by
  have positive : PALogic.PRRepresentation.PositiveComp leadY :=
    (PALogic.PRRepresentation.positiveCheckExact _).mp (by decide)
  unfold value graph
  rw [PALogic.PRRepresentation.ofPARename,
    PALogic.PRRepresentation.compileRenameShift _ positive _ _ 13 1 xFrame
      xLow xHigh (by decide) (by decide) (by decide) (by decide)]
  have args : (fun i=>L2Logic.NumberRenaming.term xFrame (pairTerms (v 2) (v 1) i)) =
      pairTerms (v 1) (v 2) := by
    funext i
    have e : i=0 ∨ i=1 := by omega
    rcases e with rfl|rfl <;> rfl
  rw [args]
  rfl
private theorem oldExist : Derives false (.imp (value leadX 14)
    (.ex0 10 (pairFormula (v 14) (v 10) (v 1)))) := by
  have h := L2Logic.RCA0.Rename.derives xFrame xFrameInject actualFirstY
  change Derives false (L2Logic.NumberRenaming.form xFrame
    (.imp (value leadY 13) (.ex0 10 (pairFormula (v 13) (v 10) (v 2))))) at h
  simp only [L2Logic.NumberRenaming.form,xGraphEq] at h
  exact h

theorem actualFirstX : Derives false (.imp oldPair
    (.imp (value leadX 14) (.eq (v 14) (v 6)))) := by
  change D [] _
  apply assumeF
  intro o
  apply assumeF
  intro graphD
  have ex := mp (lift oldExist) graphD
  apply obtainEx ex (by simp [oldPair,pairFormula,Form.freeNumVars,Term.vars,v,
    valFresh leadX 14 10 (by decide) (by decide) (by decide)]) (by decide)
  intro row
  exact eqSymm (left (pairUnique (more _ (more _ o)) row))

#print axioms actualFirstY
#print axioms actualFirstX
end Ground.Tuple.Edge
