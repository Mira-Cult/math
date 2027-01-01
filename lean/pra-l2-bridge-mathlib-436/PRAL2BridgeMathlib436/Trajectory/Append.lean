import L2Logic.RelationPRComposition
import PRAL2BridgeMathlib436.LiteralFiniteWitnessModel
import PRAL2Bridge.PRProjectedValues
import PRAL2BridgeMathlib436.LiteralComparisonReadback

set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.Arithmetized.Trajectory
open L2Logic.L2 L2Logic.ACA0.Context L2Logic.CodedOmega.Literal
open L2Logic.CodedOmega.Literal.ModelArithmetic
open L2Logic.CodedOmega.Literal.L2Transfer
open PALogic.Spec.PA PALogic.PRRepresentation
open Aperture.Bridge Aperture.Code
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
open Aperture.PRA.Packed.Parametric
variable {T:L2Logic.L2.Form→Prop}{Γ:List L2Logic.L2.Form}
attribute [local instance] Classical.propDecidable

def v2 {A:Type} (a b:A) : Fin 2→A := Aperture.PRA.push a (Aperture.PRA.push b Fin.elim0)
def v3 {A:Type} (a b c:A) : Fin 3→A := Aperture.PRA.push a (v2 b c)
def v4 {A:Type} (a b c d:A) : Fin 4→A := Aperture.PRA.push a (v3 b c d)
def v6 {A:Type} (a b c d e f:A) : Fin 6→A := Aperture.PRA.push a (Aperture.PRA.push b (v4 c d e f))

theorem mapV2 {A B:Type} (f:A→B) (a b:A) :
    (fun i=>f (v2 a b i))=v2 (f a) (f b):=by
  funext i
  refine Fin.cases rfl (fun j=>Fin.cases rfl (fun k=>Fin.elim0 k) j) i

theorem mapV3 {A B:Type} (f:A→B) (a b c:A) :
    (fun i=>f (v3 a b c i))=v3 (f a) (f b) (f c):=by
  funext i
  refine Fin.cases rfl (fun j=>Fin.cases rfl (fun k=>Fin.cases rfl (fun l=>Fin.elim0 l) k) j) i

theorem updateLookupNew (k x w v:Term)
    (h:D T Γ (graph witnessPush (v3 k x w) v)):
    D T Γ (graph lookupLiteral (v2 v k) x) := by
  let ts : Fin 4→Term := (v4 k x w v)
  let a := projectedValueCheck (n:=4) witnessPush (v3 0 1 2) 3
  let g := projectedValueCheck (n:=4) lookupLiteral (v2 3 0) 1
  have h' : D T Γ (a.formula ts) :=
    (projectedValueCheckRead witnessPush (v3 0 1 2) 3 ts).mpr h
  apply (projectedValueCheckRead lookupLiteral (v2 3 0) 1 ts).mp
  apply projectedRoster [a] g ?_ ts ?_
  · intro M _ _ xs hs
    have ha := (projectedValueCheckIff witnessPush (v3 0 1 2) 3 xs).mp (hs a (by simp))
    have hb : at3 witnessPush (xs 0) (xs 1) (xs 2)=xs 3 := by
      unfold at3; rw [mapV3] at ha; exact ha
    apply (projectedValueCheckIff lookupLiteral (v2 3 0) 1 xs).mpr
    rw [mapV2]
    change lookupM (xs 3) (xs 0)=xs 1
    rw [←hb,witnessPushModel,lookupUpdate,ite_eq_left rfl]
  · intro f hf
    have e:f=a:=by simpa using hf
    subst f
    exact h'

theorem updateLookupOld (k x w v i y:Term)
    (h:D T Γ (graph witnessPush (v3 k x w) v))
    (old:D T Γ (graph lookupLiteral (v2 w i) y))
    (lt:D T Γ (.lt i k)):
    D T Γ (graph lookupLiteral (v2 v i) y) := by
  let ts : Fin 6→Term := (v6 k x w v i y)
  let a := projectedValueCheck (n:=6) witnessPush (v3 0 1 2) 3
  let b := projectedValueCheck (n:=6) lookupLiteral (v2 2 4) 5
  let q : PR 2 := ltFlag (.proj 0) (.proj 1)
  let c := projected (n:=6) q (v2 4 0)
  let g := projectedValueCheck (n:=6) lookupLiteral (v2 3 4) 5
  have ha : D T Γ (a.formula ts) :=
    (projectedValueCheckRead witnessPush (v3 0 1 2) 3 ts).mpr h
  have hb : D T Γ (b.formula ts) :=
    (projectedValueCheckRead lookupLiteral (v2 2 4) 5 ts).mpr old
  have hc : D T Γ (c.formula ts) :=
    by unfold c ProjectedCheck.formula projected; rw [mapV2]; exact (ltFlagRead (.proj 0) (.proj 1) (v2 i k) i k (eqRefl _) (eqRefl _)).mpr lt
  apply (projectedValueCheckRead lookupLiteral (v2 3 4) 5 ts).mp
  apply projectedRoster [a,b,c] g ?_ ts ?_
  · intro M _ _ xs hs
    have ha' := (projectedValueCheckIff witnessPush (v3 0 1 2) 3 xs).mp (hs a (by simp))
    have ha'' : at3 witnessPush (xs 0) (xs 1) (xs 2)=xs 3 := by
      unfold at3; rw [mapV3] at ha'; exact ha'
    have hb' := (projectedValueCheckIff lookupLiteral (v2 2 4) 5 xs).mp (hs b (by simp))
    have hc' := (ltFlagIff (.proj 0) (.proj 1) (fun j=>xs ((v2 4 0) j))).mp (hs c (by simp))
    rw [Equations.proj,Equations.proj] at hc'
    change xs 4 <ₚ xs 0 at hc'
    have ne : xs 0 ≠ xs 4 := by
      intro e;rw [e] at hc';exact notLT _ hc'
    apply (projectedValueCheckIff lookupLiteral (v2 3 4) 5 xs).mpr
    rw [mapV2]
    change lookupM (xs 3) (xs 4)=xs 5
    rw [←ha'',witnessPushModel,lookupUpdate,ite_eq_right ne]
    rw [mapV2] at hb'
    exact hb'
  · intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl
    · exact ha
    · exact hb
    · exact hc

#print axioms updateLookupNew
#print axioms updateLookupOld
end L2Logic.Arithmetized.Trajectory
