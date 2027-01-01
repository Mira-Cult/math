import NumericBHModelCompare
import OpenTraversalRelabelPR

/-! Model-local equations for the actual raw address renaming course. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false
open scoped Classical
namespace NativeLongAsk.OrderSemantic.OpenAggregate.ModelBH
open NativeLongAsk.OrderSemantic.ModelAddress NativeLongAsk.FinitePlan.Numeric
open Aperture.PRA Aperture.Bridge Aperture.Code FiniteTrace.PRCourse
variable {M : Type} [Ops M] [Model M]
local notation "Z" => (Z:M)
local notation "O" => (O:M)

def relabelM (a w : M) := at2 relabelAddressPR a w

theorem relabelCourse (a w : M) :
    relabelM a w=courseM relabelStep (pairN a w) := by
  unfold relabelM relabelAddressPR at2
  rw [oneE,pairE,Equations.proj,Equations.proj]
  rfl

theorem atomPrevModel (a b : PR 2) (t s : M) :
    at2 (atomPrev a b) t s = priorM t s (pairN (at2 a t s) (at2 b t s)) := by
  unfold atomPrev priorM lookupPrev at2
  rw [headE,twoE,subE,oneE,predE,Equations.proj,Equations.proj,iterE,pairE]
  rfl

noncomputable def relabelLocalResult (r : M→M→M) (a w : M) : M :=
  if a=Z then Z else
  let t:=tag a
  let x:=child0 a
  let y:=child1 a
  let v:=payload a
  let make:=fun t u=>S (pairN t u)
  if t=Z then make t (r v w) else
  if t=lit 1 then make t (r v w) else
  if t=lit 2 then make t (pairN (r x w) (r y w)) else
  if t=lit 3 then a else
  if t=lit 4 then make t (pairN (r x w) (r y w)) else
  if t=lit 5 then
    if parity x=Z then make t (pairN (dbl (Packed.Rows.slot (half x) w)) y)
    else make t (pairN x (r y w))
  else Z

theorem relabelStepModel (t s : M) :
    at2 relabelStep t s=
    relabelLocalResult (fun a w=>priorM t s (pairN a w)) (F t) (G t) := by
  unfold relabelStep relabelLocalResult addrTag addrPayload addrChild₀ addrChild₁
  simp only [at2,chooseModel,eqIfModel,constantModel,Equations.zero,oneE,predE,fE,gE,
    incE,pairE,Equations.proj,Aperture.PRA.push,Fin.cases_zero,ModelAddress.tag,addrPayload,payload,child0,child1,
    addE,show ∀ a b : PR 2, eval (atomPrev a b) (push t (push s Fin.elim0)) =
      priorM t s (pairN (eval a (push t (push s Fin.elim0))) (eval b (push t (push s Fin.elim0))))
      from fun a b=>atomPrevModel a b t s,tupleLookupEval]
  rfl

theorem relabelLocalModel (a w : M) :
    relabelM a w=relabelLocalResult relabelM a w := by
  rw [relabelCourse,courseEqM,relabelStepModel,fstPair,sndPair]
  unfold relabelLocalResult
  by_cases ha : a=Z
  · simp [ha]
  · have ba:=childBounds ha
    have h0:=priorEarlier relabelStep (pairN a w) (pairN (payload a) w) (pairLeftLt ba.1)
    have h1:=priorEarlier relabelStep (pairN a w) (pairN (child0 a) w) (pairLeftLt ba.2.1)
    have h2:=priorEarlier relabelStep (pairN a w) (pairN (child1 a) w) (pairLeftLt ba.2.2)
    simp only [←relabelCourse] at h0 h1 h2
    simp only [ha,ite_false,h0,h1,h2]

#print axioms relabelLocalModel
end NativeLongAsk.OrderSemantic.OpenAggregate.ModelBH

