import GradedClocks.ArrowFloor.Rule
import GradedClockArithmetic.Candidate
import GradedClockArithmetic.NumericalMachine

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
namespace Aperture.Graded.ArrowFloor.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.Graded.ArrowFloor.Arithmetic Aperture.Bridge Aperture.Code
open Aperture.Graded
open scoped Aperture.PRA.Packed
variable {M : Type} [Ops M] [Model M]

def supportedTag (t : Nat) := t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=6 ∨ t=8 ∨ t=9 ∨ t=10
def disabledAt (t : Nat) (u a : M) :=
  if t=1 then cond (F u) Z (less (at2 remainder a (lit 5)) (lit 3) Z O) else Z

set_option linter.unusedSimpArgs false in
theorem modelDispatch (g d : Nat) (t : Nat) (h : supportedTag t)
    (x k u a : M) (xs : Fin 1→M) (X K OP A : E)
    (hx : eval X xs=x) (hk : eval K xs=k)
    (ho : eval OP xs=pairN (lit t) u) (ha : eval A xs=a) :
    eval (Graded.Code.dispatch g d X K OP A) xs=dispatch (lit g) (lit d) x k (pairN (lit t) u) a := by
  unfold supportedTag at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    simp (config := {decide := true}) only [Graded.Code.dispatch,dispatch,clock_model,pra_eval,hx,hk,ho,fstPair,sndPair,eqvLit,ite_true,ite_false]
  all_goals
    first
    | rfl
    | change eval (Wide.launchCode (constant d) X K A) xs = _
    | change eval (Wide.buildCode (constant d) X K A (left (right OP)) (right (right OP))) xs = _
    | change eval (Wide.continueCode (constant d) X K (right OP)) xs = _
    | change eval (Wide.callCode (constant d) X K (right OP)) xs = _
    | change eval (Wide.loopCode (constant d) X K (right OP)) xs = _
    | change eval (Wide.observeCode (constant d) X K) xs = _
    | change eval (Wide.askCode (constant d) K (right OP) A) xs = _
  all_goals simp (config := {decide := true}) only [clock_model,pra_eval,hx,hk,ha,ho,fstPair,sndPair]


set_option linter.unusedSimpArgs false in
theorem disabledExact (t : Nat) (u a : M) (xs : Fin 1→M) (OP A : E)
    (ho : eval OP xs=pairN (lit t) u) (ha : eval A xs=a) :
    eval (disabledCode OP A) xs = disabledAt t u a := by
  by_cases e : t=1
  · subst t
    simp only [disabledCode,disabledAt,clock_model,pra_eval,ho,ha,fstPair,sndPair,eqvLit,ite_true]
    rfl
  · simp only [disabledCode,disabledAt,clock_model,pra_eval,ho,ha,fstPair,sndPair,eqvLit,e,ite_false]
    rfl

set_option linter.unusedSimpArgs false in
theorem modelStep (d t : Nat) (h : supportedTag t) (x k u a : M) :
    at2 (transition d) (pairN x (put t u k)) a =
      cond (disabledAt t u a) (dispatch Z (lit d) x k (pairN (lit t) u) a) O := by
  unfold transition at2
  rw [oneE,pairE]
  simp only [Equations.proj]
  unfold at1
  let xs : Fin 1→M := Aperture.PRA.push (pairN (pairN x (put t u k)) a) Fin.elim0
  change eval (machine d) xs = _
  have q : eval (.proj 0 : E) xs = pairN (pairN x (put t u k)) a:=by rw [Equations.proj]; rfl
  have X : eval (left (left (.proj 0 : E))) xs=x:=by simp only [clock_model,q,fstPair]
  have OP : eval (hd (right (left (.proj 0 : E)))) xs=pairN (lit t) u:=by simp only [clock_model,pra_eval,q,fstPair,sndPair,put,headCons]
  have K : eval (tl (right (left (.proj 0 : E)))) xs=k:=by simp only [clock_model,pra_eval,q,fstPair,sndPair,put,tailCons]
  have A : eval (right (.proj 0 : E)) xs=a:=by simp only [clock_model,q,sndPair]
  change eval (chooseZero (right (left (.proj 0 : E))) (constant 0)
    (chooseZero (disabledCode (hd (right (left (.proj 0 : E)))) (right (.proj 0 : E)))
      (Graded.Code.dispatch 0 d (left (left (.proj 0 : E)))
        (tl (right (left (.proj 0 : E)))) (hd (right (left (.proj 0 : E)))) (right (.proj 0 : E)))
      (constant 1))) xs=_
  rw [chooseE,chooseE,disabledExact t u a xs _ _ OP A,modelDispatch 0 d t h x k u a xs _ _ _ _ X K OP A]
  simp only [clock_model,pra_eval,q,fstPair,sndPair,put,consN,condS]
  rfl

def pays (P : M→M→Prop) (v : M) := ∀ x k,v=out x k→P x k
def Closed (P : M→M→Prop) (d : Nat) :=
  ∀ x k,(∀ a,pays P (at2 (transition d) (pairN x k) a))→P x k

theorem paysOut {P : M→M→Prop} {x k : M} (h:P x k):pays P (out x k):=by
  intro y l e
  have eq := Equations.inj _ _ e
  have hx := congrArg F eq
  have hk := congrArg G eq
  rw [fstPair,fstPair] at hx
  rw [sndPair,sndPair] at hk
  subst y
  subst l
  exact h

theorem closedDone {P : M→M→Prop} {d : Nat} (C:Closed P d) (x:M):P x Z:=by
  apply C
  intro a y k e
  have q : at2 (transition d) (pairN x Z) a=Z:=by
    unfold transition at2
    rw [oneE,pairE]
    simp only [Equations.proj]
    unfold at1 machine
    simp only [clock_model,pra_eval,Aperture.PRA.push,Fin.cases_zero,fstPair,sndPair,condZ]
    rfl
  rw [q,out] at e
  exact (Equations.nz _ e.symm).elim

theorem paysHalt {P : M→M→Prop} {d : Nat} (C:Closed P d):pays P (O:M):=by
  have e : (O:M)=out Z Z:=by simp [O,out,pairN,addZ,triZ]
  rw [e]
  exact paysOut (closedDone C _)

theorem operation {P:M→M→Prop} {d t:Nat} (C:Closed P d)
    (h:supportedTag t) {x k u:M}
    (step : ∀ a,pays P (cond (disabledAt t u a) (dispatch Z (lit d) x k (pairN (lit t) u) a) O)) :
    P x (put t u k):=by
  apply C
  intro a
  rw [modelStep d t h]
  exact step a

#print axioms modelDispatch
#print axioms modelStep
#print axioms operation
end Aperture.Graded.ArrowFloor.Model
