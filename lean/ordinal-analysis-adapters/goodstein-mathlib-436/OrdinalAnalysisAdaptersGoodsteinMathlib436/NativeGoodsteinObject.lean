import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativeGoodsteinTowerCut
import PRALogic.Completeness
import PALogic.PRScope
import L2Logic.PAEmbedding
import OrdinalAnalysisAdaptersGoodsteinMathlib436.ClosedSourceDiagonal

/-! Literal object-PRA derivations of the raw Goodstein descent,
validity and finite-height cutoff. Exact source formula uses the same
compiled explicit numeral program, not an existentially chosen code. -/
set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.Goodstein
open Aperture Bridge Code
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
open BeeperPA.Ordinal.Coding BeeperPA.Ordinal.Coding.Model
open OrdinalProperties.Goodstein.Model
open Aperture.PRA.Object

/-- Public input order [initial input, stage]. -/
def sourceRunProgram : PR 2:=two runLiteral (.proj 1) (.proj 0)

theorem sourceRunModel {M:Type}[Ops M][Aperture.PRA.Model M](n i:M):at2 sourceRunProgram n i=runM n i:=by
  unfold sourceRunProgram at2 runM
  rw [twoE,Equations.proj,Equations.proj];rfl

theorem sourceRunExact (n i:Nat):test sourceRunProgram n i=run n i:=by
  unfold sourceRunProgram test
  rw [runTwo]
  exact literalRunExact n i

def runTm (n i:Tm):Tm:=Tm.two sourceRunProgram n i
def markerTm (n i:Tm):Tm:=Tm.two markerProgram n i
def descentMatrix : Fm:=
  .imp (.neg (.eq (runTm (.var 0) (.var 1)) .zero))
    (.eq (Tm.two rawLess (markerTm (.var 0) (.succ (.var 1))) (markerTm (.var 0) (.var 1))) (.succ .zero))
def validMatrix : Fm:=.eq (Tm.one validCode (markerTm (.var 0) (.var 1))) (.succ .zero)
def cutMatrix : Fm:=.eq (Tm.two rawLess (markerTm (.var 0) (.var 1))
  (Tm.one towerMarkerProgram (.succ (.succ (.var 0))))) (.succ .zero)

theorem descentDerives : Derives plain [] descentMatrix:=by
  apply complete
  intro M _ _ _ ν _
  simp only [descentMatrix,Fm.holds,Fm.holdsNeg,runTm,markerTm,Tm.valTwo,Tm.valSucc,Tm.valZero,Tm.val]
  rw [sourceRunModel]
  exact runMarkerDescent _ _

theorem validityDerives : Derives plain [] validMatrix:=by
  apply complete
  intro M _ _ _ ν _
  simp only [validMatrix,Fm.holds,markerTm,Tm.valOne,Tm.valTwo,Tm.valSucc,Tm.valZero,Tm.val]
  exact runMarkerValid _ _

theorem cutoffDerives : Derives plain [] cutMatrix:=by
  apply complete
  intro M _ _ _ ν _
  simp only [cutMatrix,Fm.holds,markerTm,Tm.valOne,Tm.valTwo,Tm.valSucc,Tm.valZero,Tm.val]
  exact markerCut _ _

end OrdinalProperties.Goodstein

namespace OrdinalProperties.Goodstein.Coded
open L2Logic.CodedOmega L2Logic.L2 PALogic.Spec.PA PALogic.PRRepresentation
open Aperture.Bridge Aperture.Code

def nativeZeroFormula : PALogic.Spec.PA.Form :=
  compile sourceRunProgram (v2 (PALogic.Spec.PA.Term.var 0) (.var 1)) .zero

theorem nativeZeroFormulaClosed : (extraFormula nativeZeroFormula).freeNumVars=[]:=by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro i hi
  rw [extraFormula,L2Logic.ofPA_freeNumVars] at hi
  have z:i∈nativeZeroFormula.freeVars ∧ i≠0 ∧ i≠1 := by
    simpa [totalityFormula,PALogic.Spec.PA.Form.ex,PALogic.Spec.PA.Form.freeVars,and_assoc] using hi
  rcases compile_scope sourceRunProgram (v2 (PALogic.Spec.PA.Term.var 0) (.var 1)) .zero i z.1 with h|h
  · simp [PALogic.Spec.PA.Term.vars] at h
  · obtain ⟨j,hj⟩:=h
    revert hj
    refine Fin.cases (motive:=fun j=>i∈((v2 (PALogic.Spec.PA.Term.var 0) (.var 1)) j).vars→False) ?_
      (fun k=>Fin.cases ?_ (fun t=>Fin.elim0 t) k) j
    · intro h
      have e:i=0:=by simpa [v2,PALogic.Spec.PA.Term.vars] using h
      exact z.2.1 e
    · intro h
      have e:i=1:=by change i∈(PALogic.Spec.PA.Term.var 1).vars at h;simpa [PALogic.Spec.PA.Term.vars] using h
      exact z.2.2 e

theorem nativeZeroFormulaExact (a:PALogic.Spec.PA.Env):
    nativeZeroFormula.holds a ↔ run (a 0) (a 1)=0:=by
  unfold nativeZeroFormula
  rw [compileCorrect]
  have eq:(fun j=>((v2 (PALogic.Spec.PA.Term.var 0) (.var 1)) j).eval a)=cons (a 0) (cons (a 1) Fin.elim0):=by
    funext j
    exact Fin.cases rfl (fun k=>Fin.cases rfl (fun i=>Fin.elim0 i) k) j
  rw [eq]
  exact Iff.of_eq (congrArg (fun n=>n=0) (sourceRunExact (a 0) (a 1)))

#print axioms OrdinalProperties.Goodstein.descentDerives
#print axioms OrdinalProperties.Goodstein.validityDerives
#print axioms OrdinalProperties.Goodstein.cutoffDerives
#print axioms nativeZeroFormulaClosed
#print axioms nativeZeroFormulaExact
end OrdinalProperties.Goodstein.Coded
