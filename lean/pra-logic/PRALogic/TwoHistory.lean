import PRALogic.ModelAutomation.PackedArithmetic

/-! Primitive recursion over two consecutive values. The state is an
actual Cantor-paired number in the original PR grammar. Both transition
equations are proved in every PRA model, not just in standard Nat. -/
set_option autoImplicit false
namespace Aperture.PRA.TwoHistory
open Aperture.Code Aperture.Bridge Aperture.PRA.Packed

def step {k:Nat}(f:PR (k+3)):PR (k+2):=
  let p:PR (k+2):=.proj 0
  pair (one second p) (.comp f (push (one second p) (push (one first p) (fun i=>.proj i.succ))))

def history {k:Nat}(b0 b1:PR k)(f:PR (k+3)):PR (k+1):=
  .recN (pair b0 b1) (step f)

def output {k:Nat}(b0 b1:PR k)(f:PR (k+3)):PR (k+1):=
  one first (history b0 b1 f)

variable {M:Type}[Ops M][Model M]

theorem historyZero {k:Nat}(b0 b1:PR k)(f:PR (k+3))(v:Fin k→M):
    eval (history b0 b1 f) (push Z v)=pairN (eval b0 v) (eval b1 v):=by
  unfold history
  rw [Equations.recZ,pairE]

theorem historySucc {k:Nat}(b0 b1:PR k)(f:PR (k+3))(i:M)(v:Fin k→M):
    let p:=eval (history b0 b1 f) (push i v)
    eval (history b0 b1 f) (push (S i) v)=
      pairN (G p) (eval f (push (G p) (push (F p) (push i v)))):=by
  dsimp only
  unfold history step
  rw [Equations.recS,pairE,oneE,Equations.proj,gE]
  rw [Equations.comp]
  congr 2
  funext j
  refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun z=>?_) j) j
  · simp only [push,Fin.cases_zero,oneE,Equations.proj,gE]
  · simp only [push,Fin.cases_zero,Fin.cases_succ,oneE,Equations.proj,fE]
  · simp only [push,Fin.cases_succ,Equations.proj]

theorem outputZero {k:Nat}(b0 b1:PR k)(f:PR (k+3))(v:Fin k→M):
    eval (output b0 b1 f) (push Z v)=eval b0 v:=by
  rw [output,oneE,historyZero,fE,fstPair]

theorem outputSucc {k:Nat}(b0 b1:PR k)(f:PR (k+3))(i:M)(v:Fin k→M):
    eval (output b0 b1 f) (push (S i) v)=G (eval (history b0 b1 f) (push i v)):=by
  rw [output,oneE,historySucc,fE,fstPair]

theorem outputOne {k:Nat}(b0 b1:PR k)(f:PR (k+3))(v:Fin k→M):
    eval (output b0 b1 f) (push (S Z) v)=eval b1 v:=by
  rw [outputSucc,historyZero,sndPair]

theorem outputStep {k:Nat}(b0 b1:PR k)(f:PR (k+3))(i:M)(v:Fin k→M):
    eval (output b0 b1 f) (push (S (S i)) v)=
      eval f (push (eval (output b0 b1 f) (push (S i) v))
        (push (eval (output b0 b1 f) (push i v)) (push i v))) :=by
  rw [outputSucc,historySucc,sndPair,outputSucc]
  rw [output,oneE,fE]

#print axioms outputZero
#print axioms outputOne
#print axioms outputStep
end Aperture.PRA.TwoHistory
