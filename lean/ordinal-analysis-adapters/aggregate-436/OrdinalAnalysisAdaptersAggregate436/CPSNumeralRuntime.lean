import OrdinalAnalysisAdaptersAggregate436.CPSAskRuntime
set_option autoImplicit false
namespace NativeLongAsk.OrderSemantic
open NativeLongAsk OrdinalAnalysis OrderCPS

def numeralAnswer (R : Ty) := R.ren (·+1)
def numeralX : Ty := .var 0
def numeralF (R : Ty) : Ty := .arr numeralX (C (numeralAnswer R) numeralX)
def numeralG (R : Ty) : Ty := .arr (numeralF R) (C (numeralAnswer R) (numeralF R))

def foldStepBody (_R : Ty) : Term :=
  .app (.var 1) (.lam numeralX (.app (.app (.var 5) (.var 0)) (.var 1)))

def foldStepTerm (R : Ty) : Term :=
  .lam (C (numeralAnswer R) numeralX) (.lam (kont (numeralAnswer R) numeralX) (foldStepBody R))

def foldBaseTerm (R : Ty) : Term :=
  .lam (kont (numeralAnswer R) numeralX) (.app (.var 0) (.var 1))

def foldIterTerm (R : Ty) : Term :=
  .app (.app (.spec (.var 4) (C (numeralAnswer R) numeralX)) (foldStepTerm R)) (foldBaseTerm R)

def cpsNumeralArgBody (R : Ty) : Term :=
  .app (.var 0) (.lam numeralX (foldIterTerm R))

def cpsNumeralFnBody (R : Ty) : Term :=
  .lam (kont (numeralAnswer R) (numeralF R)) (cpsNumeralArgBody R)

def cpsNumeralSpecBody (R : Ty) : Term :=
  .app (.var 0) (.lam (numeralF R) (cpsNumeralFnBody R))

def cpsNumeralSpecialized (R : Ty) (n : Nat) (e : List Value) : Value :=
  .closure (cpsNumeralSpecBody R) (numeral n::e)

def cpsNumeralFunction (R : Ty) (n : Nat) (e : List Value) (k : Value) : Value :=
  .closure (cpsNumeralFnBody R) (k::numeral n::e)

def cpsNumeralFunctionResult (R : Ty) (n : Nat) (e : List Value) (k f : Value) : Value :=
  .closure (cpsNumeralArgBody R) (f::k::numeral n::e)

def cpsNumeralArgument (R : Ty) (n : Nat) (e : List Value) (k f h : Value) : Value :=
  .closure (foldIterTerm R) (h::f::k::numeral n::e)

theorem cpsNumeralSpecRun (R : Ty) (n : Nat) (e : List Value) :
    Specialize (cpsNumeralValue R n e) (cpsNumeralSpecialized R n e) :=
  .poly (.lam _ _ _)

theorem cpsNumeralSpecApply {R : Ty} {n : Nat} {e : List Value} {k r : Value}
    (hr : Apply k (cpsNumeralFunction R n e k) r) :
    Apply (cpsNumeralSpecialized R n e) k r :=
  .closure (.app (.var rfl) (.lam _ _ _) hr)

theorem cpsNumeralFnApply (R : Ty) (n : Nat) (e : List Value) (k f : Value) :
    Apply (cpsNumeralFunction R n e k) f (cpsNumeralFunctionResult R n e k f) :=
  .closure (.lam _ _ _)

theorem cpsNumeralFnResultApply {R : Ty} {n : Nat} {e : List Value} {k f h r : Value}
    (hr : Apply h (cpsNumeralArgument R n e k f h) r) :
    Apply (cpsNumeralFunctionResult R n e k f) h r :=
  .closure (.app (.var rfl) (.lam _ _ _) hr)

def foldStepValue (R : Ty) (e : List Value) : Value :=
  .closure (.lam (kont (numeralAnswer R) numeralX) (foldStepBody R)) e

def foldValue (R : Ty) (e : List Value) : Nat → Value
  | 0 => .closure (.app (.var 0) (.var 1)) e
  | n+1 => .closure (foldStepBody R) (foldValue R e n::e)

theorem foldStepEval (R : Ty) (e : List Value) :
    Eval (foldStepTerm R) e (foldStepValue R e) := .lam _ _ _

theorem foldBaseEval (R : Ty) (e : List Value) :
    Eval (foldBaseTerm R) e (foldValue R e 0) := .lam _ _ _

theorem foldStepApply (R : Ty) (e : List Value) (n : Nat) :
    Apply (foldStepValue R e) (foldValue R e n) (foldValue R e (n+1)) :=
  .closure (.lam _ _ _)

theorem foldIteration (R : Ty) (e : List Value) (n : Nat) :
    Eval (iterateBody n) [foldValue R e 0, foldStepValue R e] (foldValue R e n) := by
  induction n with
  | zero => exact .var rfl
  | succ n ih => exact .app (.var rfl) ih (foldStepApply R e n)

theorem cpsNumeralArgApply (R : Ty) (n : Nat) (e : List Value) (k f h x : Value) :
    Apply (cpsNumeralArgument R n e k f h) x
      (foldValue R (x::h::f::k::numeral n::e) n) :=
  .closure (.app (.app (.spec (.var rfl) (.poly (.lam _ _ _)))
    (foldStepEval R _) (.closure (.lam _ _ _)))
    (foldBaseEval R _) (.closure (foldIteration R _ n)))

/-- The base executes the actual final continuation; a successor
executes the previous fold with an actual CPS application continuation. -/
def foldContinuation (R : Ty) (e : List Value) (n : Nat) (k : Value) : Value :=
  .closure (.app (.app (.var 5) (.var 0)) (.var 1)) (k::foldValue R e n::e)

theorem foldZeroApply {R : Ty} {x : Value} {e : List Value} {k r : Value}
    (h : Apply k x r) : Apply (foldValue R (x::e) 0) k r :=
  .closure (.app (.var rfl) (.var rfl) h)

theorem foldSuccessorApply {R : Ty} {e : List Value} {n : Nat} {k r : Value}
    (h : Apply (foldValue R e n) (foldContinuation R e n k) r) :
    Apply (foldValue R e (n+1)) k r :=
  .closure (.app (.var rfl) (.lam _ _ _) h)

theorem foldContinuationApply {R : Ty} {x h f k₀ nu : Value} {e : List Value}
    {n : Nat} {k a p r : Value} (hp : Apply f a p) (hr : Apply p k r) :
    Apply (foldContinuation R (x::h::f::k₀::nu::e) n k) a r :=
  .closure (.app (.app (.var rfl) (.var rfl) hp) (.var rfl) hr)

#print axioms cpsNumeralSpecRun
#print axioms cpsNumeralArgApply
#print axioms foldIteration
#print axioms foldSuccessorApply
#print axioms foldContinuationApply
end NativeLongAsk.OrderSemantic