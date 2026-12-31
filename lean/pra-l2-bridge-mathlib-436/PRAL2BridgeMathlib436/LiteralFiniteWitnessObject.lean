import PRAL2BridgeMathlib436.LiteralFiniteWitnessModel
import PRAL2BridgeMathlib436.LiteralArithmeticAbsolute
import L2Logic.RelationExistential
import L2Logic.RelationOrdinaryInduction

/-! Literal finite numerical collection of an everywhere available
witness. No global choice or externally supplied enumeration: the
witness is extended in the original object induction. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000
namespace L2Logic.CodedOmega.Literal.L2Transfer
open L2Logic.L2 L2Logic.ACA0.Context L2Logic.Arithmetized PALogic.Spec.PA PALogic.PAControls PALogic.PRRepresentation Aperture.Bridge Aperture.Code LogicCommon.Hilbert
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
open ModelArithmetic Aperture.PRA.Packed.Parametric
variable {T : L2.Form→Prop} {Γ : List L2.Form}

def collectionBody (f:PR 3) : Relation 3 := .check (three (witnessGuard f) (.proj 1) (.proj 2) (.proj 0))
def witnessBody (f:PR 3) : Relation 3 := .check (three f (.proj 1) (.proj 2) (.proj 0))

private theorem rotatedRead (f:PR 3) (w n x:Term):
    D T Γ (graph (three f (.proj 1) (.proj 2) (.proj 0)) (terms3 w n x) (.num 1)) ↔
      D T Γ (graph f (terms3 n x w) (.num 1)) := by
  let ps : Fin 3→PR 3:=Fin.cases (.proj 1) (Fin.cases (.proj 2) (fun _=>.proj 0))
  let ts:=terms3 w n x
  let zs:=terms3 n x w
  have ds:∀ i,D T Γ (graph (ps i) ts (zs i)):=by
    intro i
    refine Fin.cases (motive:=fun i=>D T Γ (graph (ps i) ts (zs i))) (eqRefl n)
      (fun j=>Fin.cases (eqRefl x) (fun k=>Fin.cases (eqRefl w) (fun z=>Fin.elim0 z) k) j) i
  exact graphCompValues f ps ts zs (.num 1) ds

theorem collectionBodyRead (f:PR 3) (w n x:Term) :
    D T Γ ((collectionBody f).compile (terms3 w n x)) ↔ D T Γ (graph (witnessGuard f) (terms3 n x w) (.num 1)) :=
  rotatedRead (witnessGuard f) w n x

#print axioms collectionBodyRead

theorem witnessBodyRead (f:PR 3) (k n x:Term) :
    D T Γ ((witnessBody f).compile (terms3 k n x)) ↔ D T Γ (graph f (terms3 n x k) (.num 1)) :=
  rotatedRead f k n x

#print axioms witnessBodyRead

def guardBase (f:PR 3) : PR 1:=three (witnessGuard f) .zero (.proj 0) .zero

theorem collectionBase (f:PR 3) (x:Term) :
    D T Γ (graph (witnessGuard f) (terms3 .zero x .zero) (.num 1)) := by
  let ts : Fin 1→Term:=fun _=>x
  let zs:=terms3 .zero x .zero
  let gs : Fin 3→PR 1:=Fin.cases .zero (Fin.cases (.proj 0) (fun _=>.zero))
  apply (graphCompValues (T:=T) (Γ:=Γ) (witnessGuard f) gs ts zs (.num 1) (fun i=>by
      refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun k=>Fin.cases ?_ (fun z=>Fin.elim0 z) k) j) i <;> exact eqRefl _)).mp
  apply (graphFromModelEquality (guardBase f) (constant 1) ?_ ts (.num 1)).mpr
  · exact graphCompIntro .succ (fun _=>.zero) ts (fun _=>.zero) _ (fun _=>eqRefl _) (eqRefl _)
  · intro M _ _ xs
    rw [guardBase,threeEActual,Equations.zero,Equations.proj,constE]
    exact witnessGuardBase f (xs 0) Z

#print axioms collectionBase

def oldGuard (f:PR 3) : PR 4:=three (witnessGuard f) (.proj 0) (.proj 1) (.proj 2)
def newWitness (f:PR 3) : PR 4:=three f (.proj 0) (.proj 1) (.proj 3)
def nextWord : PR 4:=three witnessPush (.proj 0) (.proj 3) (.proj 2)
def nextGuard (f:PR 3) : PR 4:=three (witnessGuard f) (inc (.proj 0)) (.proj 1) nextWord

theorem collectionStep (f:PR 3) (n x w k v:Term)
    (old:D T Γ (graph (witnessGuard f) (terms3 n x w) (.num 1)))
    (new:D T Γ (graph f (terms3 n x k) (.num 1)))
    (word:D T Γ (graph witnessPush (terms3 n k w) v)) :
    D T Γ (graph (witnessGuard f) (terms3 (.succ n) x v) (.num 1)) := by
  let ts:=terms4 n x w k
  let oldArgs : Fin 3→PR 4:=Fin.cases (.proj 0) (Fin.cases (.proj 1) (fun _=>.proj 2))
  let newArgs : Fin 3→PR 4:=Fin.cases (.proj 0) (Fin.cases (.proj 1) (fun _=>.proj 3))
  let wordArgs : Fin 3→PR 4:=Fin.cases (.proj 0) (Fin.cases (.proj 3) (fun _=>.proj 2))
  have o : D T Γ (graph (oldGuard f) ts (.num 1)):=
    (graphCompValues (T:=T) (Γ:=Γ) (witnessGuard f) oldArgs ts (terms3 n x w) _ (fun i=>by
      refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun k=>Fin.cases ?_ (fun z=>Fin.elim0 z) k) j) i <;> exact eqRefl _)).mpr old
  have ne : D T Γ (graph (newWitness f) ts (.num 1)):=
    (graphCompValues (T:=T) (Γ:=Γ) f newArgs ts (terms3 n x k) _ (fun i=>by
      refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun k=>Fin.cases ?_ (fun z=>Fin.elim0 z) k) j) i <;> exact eqRefl _)).mpr new
  have dw : D T Γ (graph nextWord ts v):=
    (graphCompValues (T:=T) (Γ:=Γ) witnessPush wordArgs ts (terms3 n k w) _ (fun i=>by
      refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun k=>Fin.cases ?_ (fun z=>Fin.elim0 z) k) j) i <;> exact eqRefl _)).mpr word
  have next : D T Γ (graph (nextGuard f) ts (.num 1)):= by
    apply graphFromModelPredicateImp2 (oldGuard f) (newWitness f) (nextGuard f) ?_ ts o ne
    intro M _ _ xs h1 h2
    simp only [oldGuard,newWitness,nextGuard,nextWord,threeEActual,Equations.proj,incE,witnessPushModel] at h1 h2 ⊢
    exact witnessGuardStep f (xs 0) (xs 1) (xs 2) (xs 3) h1 h2
  let gs : Fin 3→PR 4:=Fin.cases (inc (.proj 0)) (Fin.cases (.proj 1) (fun _=>nextWord))
  have sn:D T Γ (graph (inc (.proj 0)) ts (.succ n)):=
    graphCompIntro .succ (fun _=>.proj 0) ts (fun _=>n) (.succ n) (fun _=>eqRefl _) (eqRefl _)
  let zs:=terms3 (.succ n) x v
  have ds:∀ i,D T Γ (graph (gs i) ts (zs i)):=by
    intro i
    refine Fin.cases (motive:=fun i=>D T Γ (graph (gs i) ts (zs i))) sn
      (fun j=>Fin.cases (eqRefl x) (fun k=>Fin.cases dw (fun z=>Fin.elim0 z) k) j) i
  exact (graphCompValues (witnessGuard f) gs ts zs (.num 1) ds).mp next

#print axioms collectionStep

end L2Logic.CodedOmega.Literal.L2Transfer
