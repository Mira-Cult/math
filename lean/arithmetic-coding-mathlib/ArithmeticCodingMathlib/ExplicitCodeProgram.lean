import ArithmeticCodingMathlib.ExplicitUniversalMachine
import ArithmeticCodingMathlib.ExplicitCodeBuilders
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Aperture.ComputabilityBridge.ExplicitCode
open Nat.Partrec.Code Denumerable Encodable
open Aperture.ComputabilityBridge.RecursiveReceipt (explicitUniversalMachine explicitUniversalMachineExact)

abbrev M := Nat.Partrec.Code

/-- Perform a partial computation and then pass the original input and
its result to the next code. This is ordinary executable code syntax. -/
def bindCode (f g : M) : M := .comp g (.pair .id f)

theorem bindCodeEval (f g : M) (n : Nat) :
    (bindCode f g).eval n=(f.eval n).bind (fun a=>g.eval (Nat.pair n a)) := by
  change (((Nat.Partrec.Code.id.eval n).map Nat.pair).bind (fun p=>(f.eval n).map p)).bind g.eval=_
  rw [eval_id,Part.map_some,Part.bind_some,Part.bind_map]

def applyIndexCode (f x : M) : M := .comp explicitUniversalMachine (.pair f x)

theorem applyIndexCodeEval (f x : M) (n : Nat) :
    (applyIndexCode f x).eval n=(f.eval n).bind (fun w=>(x.eval n).bind (fun a=>(ofNat M w).eval a)) := by
  change (((f.eval n).map Nat.pair).bind (fun p=>(x.eval n).map p)).bind explicitUniversalMachine.eval=_
  rw [Part.bind_map,Part.bind_assoc]
  apply congrArg (Part.bind (f.eval n))
  funext w
  rw [Part.bind_map]
  congr 1
  funext a
  exact explicitUniversalMachineExact w a

theorem applyIndexTotalArgs {f x : M} {n w a : Nat}
    (hf : f.eval n=Part.some w) (hx : x.eval n=Part.some a) :
    (applyIndexCode f x).eval n=(ofNat M w).eval a := by
  rw [applyIndexCodeEval,hf,hx,Part.bind_some,Part.bind_some]

/-- Ordinary code construction for a computation on two evaluated
arguments. The program body is supplied as code, not opaque function. -/
def binaryApply (body f x : M) : M := .comp body (.pair f x)

theorem binaryApplyEval (body f x : M) (n : Nat) :
    (binaryApply body f x).eval n=(f.eval n).bind (fun w=>(x.eval n).bind (fun a=>body.eval (Nat.pair w a))) := by
  change (((f.eval n).map Nat.pair).bind (fun p=>(x.eval n).map p)).bind body.eval=_
  rw [Part.bind_map,Part.bind_assoc]
  apply congrArg (Part.bind (f.eval n))
  funext w
  rw [Part.bind_map]

theorem binaryApplyTotal {body f x : M} {n w a : Nat}
    (hf : f.eval n=Part.some w) (hx : x.eval n=Part.some a) :
    (binaryApply body f x).eval n=body.eval (Nat.pair w a) := by
  rw [binaryApplyEval,hf,hx,Part.bind_some,Part.bind_some]

/-- Primitive-recursive code-index currying with a fixed body. -/
def curryMaker (f : M) : M := .comp curryIndexMachine (.pair (.const (Encodable.encode f)) .id)
theorem curryMakerEval (f : M) (n : Nat) :
    (curryMaker f).eval n=Part.some (Encodable.encode (f.curry n)) := by
  apply evalComp (evalPair (eval_const _ _) (eval_id n))
  exact curryIndexEval f n

#print axioms bindCodeEval
#print axioms applyIndexCodeEval
#print axioms curryMakerEval
end Aperture.ComputabilityBridge.ExplicitCode
