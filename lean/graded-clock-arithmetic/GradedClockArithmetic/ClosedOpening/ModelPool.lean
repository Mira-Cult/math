import GradedClockArithmetic.ClosedOpening.ModelStep
import GradedClockArithmetic.ClosedOpening.ModelGap

/-! Literal finite pool representation in arbitrary PRA models;
the external roster is finite but payload values are unrestricted
model numbers. -/
set_option autoImplicit false
namespace Aperture.Graded.Port.Numerical.Physical
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open Aperture.Graded.ArrowFloor.Arithmetic Aperture.Graded.ArrowFloor.Model
open scoped Aperture.PRA.Packed
variable {M : Type} [Ops M] [Model M]

def packModel : List M → M
  | [] => Z
  | x::xs => consN x (packModel xs)

def poolModel (xs : List M) : M := pairN (lit xs.length) (packModel xs)

theorem poolLength (xs : List M) : F (poolModel xs) = lit xs.length :=
  fstPair _ _

theorem poolWord (xs : List M) : G (poolModel xs) = packModel xs :=
  sndPair _ _

theorem prependPool (x : M) (xs : List M) :
    prepend x (poolModel xs) = poolModel (x::xs) := by
  rw [prepend,poolLength,poolWord]
  rfl

theorem getPack (xs : List M) (i : Nat) :
    getAt (packModel xs) (lit i) = xs[i]?.getD Z := by
  induction xs generalizing i with
  | nil =>
    unfold packModel getAt
    have e : run tails (lit i) (Z:M) = Z := by
      apply runStable
      unfold at1 tails
      rw [tailE,Equations.proj]
      change tail (Z:M) = Z
      unfold tail
      rw [predZ,sndZ]
    rw [e]
    unfold head
    rw [predZ,fstZ]
    simp
  | cons x xs ih =>
    cases i with
    | zero =>
      rw [packModel,show (lit 0:M)=Z from rfl,getZero]
      rfl
    | succ i =>
      rw [packModel,show (lit (i+1):M)=S (lit i) from rfl,getSucc,ih]
      rfl

theorem getPool (xs : List M) (i : Nat) :
    getAt (G (poolModel xs)) (lit i) = xs[i]?.getD Z := by
  rw [poolWord,getPack]

theorem revOneModel (f : PR 1) (i : M) (l a : List M) :
    at1 (revStep f) (pairN (packModel (i::l)) (packModel a)) =
      pairN (packModel l) (packModel (at1 f i :: a)) := by
  unfold at1 revStep
  simp only [pairE,tailE,oneE,headE,incE,Equations.proj,packModel,fE,gE,
    Aperture.PRA.push,Fin.cases_zero,fstPair,sndPair,headCons,tailCons]
  rfl

theorem revManyModel (f : PR 1) (l a : List M) :
    run (revStep f) (lit l.length) (pairN (packModel l) (packModel a)) =
      pairN Z (packModel ((l.map (at1 f)).reverse ++ a)) := by
  induction l generalizing a with
  | nil =>
    rw [List.length_nil,show (lit 0:M)=Z from rfl,runZ]
    rfl
  | cons i l ih =>
    rw [List.length_cons,show (lit (l.length+1):M)=S (lit l.length) from rfl,
      Aperture.Graded.ArrowFloor.Arithmetic.runFirst,revOneModel,ih]
    simp

theorem revMapModel (f : PR 1) (l : List M) :
    at2 (revMap f) (lit l.length) (packModel l) = packModel ((l.map (at1 f)).reverse) := by
  unfold at2 revMap
  rw [oneE,twoE,pairE,Equations.proj,Equations.proj,Equations.zero]
  change G (run (revStep f) (lit l.length) (pairN (packModel l) Z)) = _
  rw [show (Z:M)=packModel [] from rfl,revManyModel,sndPair,List.append_nil]

theorem mapModel (f : PR 1) (l : List M) :
    at2 (mapCode f) (lit l.length) (packModel l) = packModel (l.map (at1 f)) := by
  unfold at2 mapCode
  rw [twoE,twoE,Equations.proj,Equations.proj]
  change at2 (revMap (.proj 0)) (lit l.length) (at2 (revMap f) (lit l.length) (packModel l)) = _
  rw [revMapModel]
  have h := revMapModel (.proj 0) ((l.map (at1 f)).reverse)
  rw [List.length_reverse,List.length_map] at h
  rw [h,show at1 (.proj 0 : PR 1) = (id : M→M) from by
    funext x; unfold at1; rw [Equations.proj]; rfl,List.map_id,List.reverse_reverse]

def shiftedSlot (d : Nat) (x : M) := guardBox (lit d) (shift O) Z x

theorem moveSlotModel (d : Nat) (x : M) :
    at1 (Graded.Code.moveSlot d) x = shiftedSlot d x := by
  unfold at1 Graded.Code.moveSlot shiftedSlot
  rw [guardBoxE,constE,constE,constE,Equations.proj]
  change guardBox (lit d) (lit (Aperture.Batch.encode 0 (Aperture.Batch.encode 1 0))) Z x =
    guardBox (lit d) (shift O) Z x
  rw [litPair,litPair]
  rfl

theorem movePoolModel (d : Nat) (xs : List M) :
    movePool (lit d) (poolModel xs) = poolModel (xs.map (shiftedSlot d)) := by
  let s := Aperture.PRA.push (poolModel xs) (Fin.elim0 : Fin 0→M)
  have e := movePoolAt d (.proj 0) s
  rw [Equations.proj] at e
  change eval (Graded.Code.movePool d (.proj 0)) s = movePool (lit d) (poolModel xs) at e
  rw [← e]
  unfold Graded.Code.movePool
  rw [pairE,twoE,FE,GE,Equations.proj]
  change pairN (F (poolModel xs)) (at2 (mapCode (Graded.Code.moveSlot d))
    (F (poolModel xs)) (G (poolModel xs))) = _
  rw [poolLength,poolWord,mapModel]
  have eq : at1 (Graded.Code.moveSlot d) = (shiftedSlot d : M→M) := funext (moveSlotModel d)
  rw [eq,poolModel,List.length_map]

/-- The exact shift used for a captured pool moves every old age one
place forward; it is not the previous identity guard. -/
theorem moveSlotSees (d : Nat) (x i v : M)
    (h : G x = consN Z (pairN i v)) :
    G (shiftedSlot d x) = consN Z (pairN (S i) v) := by
  have map : linkAt Z Z (shift O) i = S (S i) := by
    rw [shiftLink,condZ,show (i ⊕ₚ O)=S i from by rw [O,addS,addZ]]
  exact guardSees (lit d) (shift O) Z x i (S i) v map h

#print axioms getPool
#print axioms movePoolModel
#print axioms moveSlotSees
end Aperture.Graded.Port.Numerical.Physical
