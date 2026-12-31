import ArithmeticCodingMathlib.LiteralRecursiveMachine
import ArithmeticCoding.PrimitiveOps
set_option autoImplicit false
namespace Aperture.ComputabilityBridge.ExplicitCode
open Nat.Partrec.Code
open Denumerable Encodable
open Aperture.ComputabilityBridge (evalPair evalComp leftEval rightEval literalCompile compileEval)
open Aperture.Bridge Aperture.Code

def predLoop : Nat.Partrec.Code := .prec .zero (.comp .left .right)
def explicitPredecessor : Nat.Partrec.Code := .comp predLoop (.pair .zero .id)

theorem predLoopEval (a n : Nat) : predLoop.eval (Nat.pair a n)=Part.some (n-1) := by
  induction n with
  | zero=>rw [predLoop,eval_prec_zero];rfl
  | succ n ih=>
    unfold predLoop
    rw [eval_prec_succ,show (Nat.Partrec.Code.prec .zero (.comp .left .right)).eval (Nat.pair a n)=Part.some (n-1) from ih]
    simp only [Part.bind_eq_bind,Part.bind_some]
    exact evalComp (rightEval a (Nat.pair n (n-1))) (leftEval n (n-1))

theorem explicitPredecessorEval (n : Nat) : explicitPredecessor.eval n=Part.some (n-1) :=
  evalComp (evalPair rfl (eval_id n)) (predLoopEval 0 n)

def explicitTermExtendBody : Nat.Partrec.Code :=
  .pair (.comp .left .right)
    (.comp .succ (.pair .left (.comp .right .right)))
def explicitTypeExtendBody : Nat.Partrec.Code :=
  .pair (.comp .succ (.pair .left (.comp .left .right)))
    (.comp .right .right)

def explicitTermExtend : Nat.Partrec.Code := .comp explicitTermExtendBody explicitPredecessor
def explicitTypeExtend : Nat.Partrec.Code := .comp explicitTypeExtendBody explicitPredecessor

theorem leftOf (n : Nat) : eval .left n=Part.some n.unpair.1 := rfl
theorem rightOf (n : Nat) : eval .right n=Part.some n.unpair.2 := rfl

theorem explicitTermExtendBodyEval (p : Nat) :
    explicitTermExtendBody.eval p=Part.some (Nat.pair p.unpair.2.unpair.1 (Nat.pair p.unpair.1 p.unpair.2.unpair.2+1)) := by
  apply evalPair
  · exact evalComp (rightOf p) (leftOf p.unpair.2)
  · exact evalComp (evalPair (leftOf p) (evalComp (rightOf p) (rightOf p.unpair.2))) rfl

def termExtendRuntime (n : Nat) : Nat :=
  let p:=(n-1).unpair
  let e:=p.2.unpair
  Nat.pair e.1 (Nat.pair p.1 e.2+1)
def typeExtendRuntime (n : Nat) : Nat :=
  let p:=(n-1).unpair
  let e:=p.2.unpair
  Nat.pair (Nat.pair p.1 e.1+1) e.2

theorem explicitTermExtendEval (n : Nat) :
    explicitTermExtend.eval n=Part.some (termExtendRuntime n) := by
  unfold explicitTermExtend
  exact evalComp (explicitPredecessorEval n) (explicitTermExtendBodyEval (n-1))

theorem explicitTypeExtendBodyEval (p : Nat) :
    explicitTypeExtendBody.eval p=Part.some (Nat.pair (Nat.pair p.unpair.1 p.unpair.2.unpair.1+1) p.unpair.2.unpair.2) := by
  apply evalPair
  · exact evalComp (evalPair (leftOf p) (evalComp (rightOf p) (leftOf p.unpair.2))) rfl
  · exact evalComp (rightOf p) (rightOf p.unpair.2)

theorem explicitTypeExtendEval (n : Nat) :
    explicitTypeExtend.eval n=Part.some (typeExtendRuntime n) :=
  evalComp (explicitPredecessorEval n) (explicitTypeExtendBodyEval (n-1))

/-- Numerical code-index constructors, directly built from Code.prec,
Code.comp and Code.pair. No use of existential code choice. -/
def fourSuccessors : Nat.Partrec.Code := .comp .succ (.comp .succ (.comp .succ .succ))
def scaleFourLoop : Nat.Partrec.Code := .prec .zero (.comp fourSuccessors (.comp .right .right))
def scaleFour : Nat.Partrec.Code := .comp scaleFourLoop (.pair .zero .id)

theorem fourSuccessorsEval (n : Nat) : fourSuccessors.eval n=Part.some (n+4) := by
  unfold fourSuccessors
  exact evalComp (evalComp (evalComp (show eval .succ n=Part.some (n+1) from rfl) rfl) rfl) rfl
theorem scaleFourLoopEval (a n : Nat) : scaleFourLoop.eval (Nat.pair a n)=Part.some (4*n) := by
  induction n with
  | zero=>rw [scaleFourLoop,eval_prec_zero];rfl
  | succ n ih=>
    unfold scaleFourLoop
    rw [eval_prec_succ,show (Nat.Partrec.Code.prec .zero (.comp fourSuccessors (.comp .right .right))).eval (Nat.pair a n)=Part.some (4*n) from ih]
    simp only [Part.bind_eq_bind,Part.bind_some]
    have h := evalComp (evalComp (rightEval a (Nat.pair n (4*n))) (rightEval n (4*n))) (fourSuccessorsEval (4*n))
    rw [show 4*(n+1)=4*n+4 by omega]
    exact h
theorem scaleFourEval (n : Nat) : scaleFour.eval n=Part.some (4*n) :=
  evalComp (evalPair rfl (eval_id n)) (scaleFourLoopEval 0 n)

def pairIndexMachine : Nat.Partrec.Code := .comp fourSuccessors scaleFour
def compIndexMachine : Nat.Partrec.Code := .comp (.comp .succ (.comp .succ fourSuccessors)) scaleFour

theorem pairIndexEval (a b : Nat.Partrec.Code) :
    pairIndexMachine.eval (Nat.pair (Encodable.encode a) (Encodable.encode b))=Part.some (Encodable.encode (.pair a b : Nat.Partrec.Code)) := by
  have e : Encodable.encode (.pair a b : Nat.Partrec.Code)=4*Nat.pair (Encodable.encode a) (Encodable.encode b)+4 := by
    change 2*(2*Nat.pair (Encodable.encode a) (Encodable.encode b))+4=_
    omega
  rw [e]
  exact evalComp (scaleFourEval _) (fourSuccessorsEval _)

theorem compIndexEval (a b : Nat.Partrec.Code) :
    compIndexMachine.eval (Nat.pair (Encodable.encode a) (Encodable.encode b))=Part.some (Encodable.encode (.comp a b : Nat.Partrec.Code)) := by
  have e : Encodable.encode (.comp a b : Nat.Partrec.Code)=4*Nat.pair (Encodable.encode a) (Encodable.encode b)+6 := by
    change 2*(2*Nat.pair (Encodable.encode a) (Encodable.encode b)+1)+4=_
    omega
  rw [e]
  exact evalComp (scaleFourEval _) (evalComp (evalComp (fourSuccessorsEval _) rfl) rfl)

def constIndexLoop : Nat.Partrec.Code :=
  .prec .zero (.comp compIndexMachine (.pair (.const 1) (.comp .right .right)))
def constIndexMachine : Nat.Partrec.Code := .comp constIndexLoop (.pair .zero .id)

theorem constIndexLoopEval (a n : Nat) :
    constIndexLoop.eval (Nat.pair a n)=Part.some (Encodable.encode (.const n : Nat.Partrec.Code)) := by
  induction n with
  | zero=>rw [constIndexLoop,eval_prec_zero];rfl
  | succ n ih=>
    unfold constIndexLoop
    rw [eval_prec_succ,show (Nat.Partrec.Code.prec .zero (.comp compIndexMachine (.pair (.const 1) (.comp .right .right)))).eval
      (Nat.pair a n)=Part.some (Encodable.encode (.const n : Nat.Partrec.Code)) from ih]
    simp only [Part.bind_eq_bind,Part.bind_some]
    apply evalComp (evalPair (eval_const _ _) (evalComp (rightEval a (Nat.pair n (Encodable.encode (.const n : Nat.Partrec.Code)))) (rightEval n _)))
    exact compIndexEval .succ (.const n)

theorem constIndexEval (n : Nat) :
    constIndexMachine.eval n=Part.some (Encodable.encode (.const n : Nat.Partrec.Code)) :=
  evalComp (evalPair rfl (eval_id n)) (constIndexLoopEval 0 n)

def curryIndexMachine : Nat.Partrec.Code :=
  .comp compIndexMachine (.pair .left (.comp pairIndexMachine
    (.pair (.comp constIndexMachine .right) (.const (Encodable.encode (Nat.Partrec.Code.id))))))

theorem curryIndexEval (c : Nat.Partrec.Code) (e : Nat) :
    curryIndexMachine.eval (Nat.pair (Encodable.encode c) e)=Part.some (Encodable.encode (c.curry e)) := by
  apply evalComp (evalPair (leftEval _ _) ?_) (compIndexEval c (.pair (.const e) .id))
  exact evalComp (evalPair (evalComp (rightEval _ _) (constIndexEval e)) (eval_const _ _))
    (pairIndexEval (.const e) .id)

def witnessEnvConsCode : Nat.Partrec.Code := .comp .succ (.pair .right .left)
def witnessClosureRuntime (b e : Nat) : Nat := Encodable.encode ((Nat.Partrec.Code.comp (ofNat Nat.Partrec.Code b) witnessEnvConsCode).curry e)

def explicitClosureMaker : Nat.Partrec.Code :=
  .comp curryIndexMachine (.pair (.comp compIndexMachine (.pair .left (.const (Encodable.encode witnessEnvConsCode)))) .right)

theorem explicitClosureMakerEval (b e : Nat) :
    explicitClosureMaker.eval (Nat.pair b e)=Part.some (witnessClosureRuntime b e) := by
  have h := evalPair (evalComp (evalPair (leftEval b e) (eval_const _ _))
    (by simpa using compIndexEval (ofNat Nat.Partrec.Code b) witnessEnvConsCode)) (rightEval b e)
  exact evalComp h (curryIndexEval _ _)

def unaryMachine (p : PR 1) : Nat.Partrec.Code :=
  .comp (literalCompile p) (.pair .id .zero)
theorem unaryMachineEval (p : PR 1) (n : Nat) :
    (unaryMachine p).eval n=Part.some (unary p n) :=
  evalComp (evalPair (eval_id n) rfl) (compileEval p (cons n Fin.elim0))

def binaryMachine (p : PR 2) : Nat.Partrec.Code :=
  .comp (literalCompile p) (.pair .left (.pair .right .zero))
theorem binaryMachineEval (p : PR 2) (a b : Nat) :
    (binaryMachine p).eval (Nat.pair a b)=Part.some (test p a b) :=
  evalComp (evalPair (leftEval a b) (evalPair (rightEval a b) rfl)) (compileEval p (cons a (cons b Fin.elim0)))

def ternaryMachine (p : PR 3) : Nat.Partrec.Code :=
  .comp (literalCompile p) (.pair .left (.pair (.comp .left .right) (.pair (.comp .right .right) .zero)))
theorem ternaryMachineEval (p : PR 3) (a b c : Nat) :
    (ternaryMachine p).eval (Nat.pair a (Nat.pair b c))=Part.some (p.eval (cons a (cons b (cons c Fin.elim0)))) :=
  evalComp (evalPair (leftEval _ _) (evalPair (evalComp (rightEval _ _) (leftEval _ _))
    (evalPair (evalComp (rightEval _ _) (rightEval _ _)) rfl))) (compileEval p (cons a (cons b (cons c Fin.elim0))))

def selectZeroMachine : Nat.Partrec.Code :=
  ternaryMachine (chooseZero (PR.proj 0) (.proj 1) (.proj 2))
theorem selectZeroMachineEval (k x y : Nat) :
    selectZeroMachine.eval (Nat.pair k (Nat.pair x y))=Part.some (if k=0 then x else y) := by
  rw [selectZeroMachine,ternaryMachineEval,runChoose]
  rfl

#print axioms unaryMachineEval
#print axioms binaryMachineEval
#print axioms selectZeroMachineEval
#print axioms explicitPredecessorEval
#print axioms explicitTermExtendEval
#print axioms explicitTypeExtendEval
#print axioms explicitClosureMakerEval
end Aperture.ComputabilityBridge.ExplicitCode
