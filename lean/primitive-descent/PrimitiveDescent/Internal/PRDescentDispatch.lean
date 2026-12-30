import PrimitiveDescent.Internal.PRDescentOps

/-! One encoded physical step and its corresponding observable control digit. -/
namespace Aperture.Graded.PrimitiveDescent.Encoded
open Aperture.Bridge
open Aperture.Batch hiding bit
open Aperture.KB hiding legal legalExact
open Aperture.Code (bit E unary one two left right pair hd tl inc pred constant consCode
  chooseZero eqIf neg sub add revStep revMap mapCode iterate loop
  ltIf runOne runPair runTwo runChoose runInc runLt runConstant runIterate constEq
  varEq pairEq leftEq rightEq consEq tlEq hdEq incEq zeroEq ifEq predEq ltEq negEq addEq)
open Aperture.Graded.Code (V frame make makeGuard link box pool readPool
  ret push args block gapCode stack state retEq pushEq makeEq applyTwo
  guardExact gapExact hitExact readExact negBit)

def dispatch (d root x k op : E) :=
  let t := left op
  let u := right op
  eqIf t (constant 0) (Wide.dispatch 0 d x k op root)
    (eqIf t (constant 1) (build d x k (left u) (right u))
      (eqIf t (constant 7) (wire d x k (left u) (left (right u)) (right (right u)))
        (Wide.dispatch 0 d x k op (constant 0))))

theorem dispatchSpec {d root x k op : E} {s width r v ks o}
    (hd : unary d s = width) (hr : unary root s = r)
    (hx : unary x s = box v) (hk : unary k s = stack ks) (ho : unary op s = Code.instr o) :
    unary (dispatch d root x k op) s =
      state (step (privateRules width r) v ks 0 o) + 1 := by
  cases o <;> simp (config := { decide := true }) only
    [dispatch,ifEq,leftEq,ho,Code.instr,decoded,constEq,ite_true,ite_false]
  case build =>
    apply buildSpec r hd hx hk <;> simp only [clock_code,ho]
  case wire =>
    apply wireSpec r hd hx hk <;> simp only [clock_code,ho]
  case loop n f =>
    rw [Wide.dispatchSpec,hd,Code.dispatchExact 0 width hx hk ho]
    cases n <;> rfl
  all_goals
    rw [Wide.dispatchSpec,hd,Code.dispatchExact 0 width hx hk ho]
    first | rw [hr]; rfl | rfl

def outBody (p l : E) :=
  let t := left (right p)
  let a := right (right p)
  let i := pickIndex a l
  chooseZero t (chooseZero (left p) i (add (add i i) (add i (add i i)))) t

def outWire (w : E) :=
  let t := left (right w)
  let a := right (right w)
  chooseZero t (constant 0)
    (eqIf t (constant 1) (chooseZero (left w) (inc a) (inc (inc (inc a))))
      (eqIf t (constant 2) (constant 1) (constant 2)))

def emit (root op : E) :=
  let t := left op
  let u := right op
  eqIf t (constant 0) (left root)
    (eqIf t (constant 1) (outBody (left u) (right u))
      (eqIf t (constant 7) (outWire (left u)) (constant 0)))

variable {g d : Nat}

theorem outBodySpec {p l : E} {s} {b : Raw.Body g d} {vs}
    (hp : unary p s = body b) (hl : unary l s = pool vs) :
    unary (outBody p l) s = Raw.bodyCode b vs.length := by
  have a : unary (right (right p)) s = arg (body b) := by rw [rightEq,rightEq,hp]; rfl
  simp only [outBody,zeroEq,addEq,indexSpec a hl,leftEq,rightEq,hp]
  obtain ⟨n,q,sz,ok⟩ := b
  cases q <;> simp [Raw.bodyCode,body,ticket,arg,decoded]
  split <;> omega

theorem outWireSpec {p : E} {s} {b : Raw.Stencil g}
    (hp : unary p s = stencil b) :
    unary (outWire p) s = Raw.wireCode b := by
  obtain ⟨n,q,sz⟩ := b
  cases q <;> simp [outWire,zeroEq,ifEq,incEq,constEq,leftEq,rightEq,hp,
    Raw.wireCode,stencil,card,decoded]

theorem emitSpec {root op : E} {s} {b : Raw.Body g d} {o : Raw.Instr g d}
    (hr : unary root s = body b) (ho : unary op s = Code.instr (instr o)) :
    unary (emit root op) s = (Raw.control b o).getD 0 := by
  cases o <;> simp (config := { decide := true }) only
    [emit,ifEq,leftEq,hr,ho,instr,Code.instr,decoded,constEq,ite_true,ite_false,Raw.control,Option.getD]
  case launch =>
    obtain ⟨n,p,sz,ok⟩ := b
    cases p <;> simp [body,ticket,decoded]
  case build p l =>
    simpa only [List.length_map] using
      (outBodySpec (b:=p) (vs:=l.map erase) (p:=left (right op)) (l:=right (right op))
        (s:=s) (by simp only [clock_code,ho,instr]) (by simp only [clock_code,ho,instr]))
  case wire w z r =>
    exact outWireSpec (b:=w) (by simp only [clock_code,ho,instr])

#print axioms dispatchSpec
#print axioms emitSpec
end Aperture.Graded.PrimitiveDescent.Encoded
