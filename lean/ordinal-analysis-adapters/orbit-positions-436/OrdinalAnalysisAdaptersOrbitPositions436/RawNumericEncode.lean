import OrdinalAnalysisAdaptersOrbitPositions436.CourseValueTable
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000
set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false
namespace NativeLongAsk.OrderSemantic.OrbitPosition
open ParameterFreeReaders.Buchholz (code uncode code_uncode uncode_code code_arg_lt code_tail_lt pair_strict)
open Aperture.Batch (decoded encoded)
open Aperture.Bridge Aperture.Code

def rawTag (n:Nat):Nat:=(dec (n-1)).1
def rawLeft (n:Nat):Nat:=(dec (dec (n-1)).2).1
def rawRight (n:Nat):Nat:=(dec (dec (n-1)).2).2

theorem rawTagCode (i:Nat)(a b:RawTerm):rawTag (code (.cons i a b))=i:=by
  simp [rawTag,ParameterFreeReaders.Buchholz.code,decoded]
theorem rawLeftCode (i:Nat)(a b:RawTerm):rawLeft (code (.cons i a b))=code a:=by
  simp [rawLeft,ParameterFreeReaders.Buchholz.code,decoded]
theorem rawRightCode (i:Nat)(a b:RawTerm):rawRight (code (.cons i a b))=code b:=by
  simp [rawRight,ParameterFreeReaders.Buchholz.code,decoded]

theorem rawTagComp:Computable rawTag:=fstComp.comp predComp
theorem rawLeftComp:Computable rawLeft:=fstComp.comp (sndComp.comp predComp)
theorem rawRightComp:Computable rawRight:=sndComp.comp (sndComp.comp predComp)



def rawEncodeStep (f:Nat→Nat)(n:Nat)(l:List Nat):Nat:=
  if n=0 then atomCode 8 else
    pairCode 9 (f (rawTag n)) (pairCode 10 (prev 0 n l (rawLeft n)) (prev 0 n l (rawRight n)))

def rawEncodeNum (f:Nat→Nat):Nat→Nat:=tableAt (rawEncodeStep f)

theorem rawEncodeStepComp {f:Nat→Nat}(hf:Computable f):
    Computable₂ (rawEncodeStep f):=by
  have z:Computable (fun p:Nat×List Nat=>decide (p.1=0)):=boolEqComp Computable.fst (Computable.const 0)
  have l:Computable (fun p:Nat×List Nat=>prev 0 p.1 p.2 (rawLeft p.1)):=
    prevComp 0 Computable.fst Computable.snd (rawLeftComp.comp Computable.fst)
  have r:Computable (fun p:Nat×List Nat=>prev 0 p.1 p.2 (rawRight p.1)):=
    prevComp 0 Computable.fst Computable.snd (rawRightComp.comp Computable.fst)
  have b:Computable (fun p:Nat×List Nat=>pairCode 10 (prev 0 p.1 p.2 (rawLeft p.1)) (prev 0 p.1 p.2 (rawRight p.1))):=
    pairComp (Computable.const 10) l r
  have c:Computable (fun p:Nat×List Nat=>pairCode 9 (f (rawTag p.1))
      (pairCode 10 (prev 0 p.1 p.2 (rawLeft p.1)) (prev 0 p.1 p.2 (rawRight p.1)))):=
    pairComp (Computable.const 9) (hf.comp (rawTagComp.comp Computable.fst)) b
  exact (ifComp z (Computable.const (atomCode 8)) c).to₂.of_eq
    (fun p=>by rcases p with ⟨n,l⟩;by_cases h:n=0 <;> simp [h,rawEncodeStep])

theorem rawEncodeNumComp {f:Nat→Nat}(hf:Computable f):Computable (rawEncodeNum f):=
  tableAtComp (rawEncodeStepComp hf)



theorem rawEncodeNumExact {I:Index}(e:Encoding I)(t:RawTerm):
    rawEncodeNum (fun n=>(e.encode n).code) (code t)=(rawEncode e t).code:=by
  let f : Nat→Nat:=fun n=>(e.encode n).code
  change rawEncodeNum f (code t)=(rawEncode e t).code
  induction t with
  | zero=>change atomCode 8=(rawEncode e .zero).code; exact atomCodeExact 8
  | cons i a b ia ib=>
    have hn:code (.cons i a b)≠0:=Nat.succ_ne_zero _
    change tableAt (rawEncodeStep f) (code (.cons i a b))=_
    rw [tableAt,rawEncodeStep,ite_eq_right hn,rawTagCode,rawLeftCode,rawRightCode]
    rw [prevTable 0 (rawEncodeStep f) (code (.cons i a b)) (code a) (code_arg_lt i a b),
        prevTable 0 (rawEncodeStep f) (code (.cons i a b)) (code b) (code_tail_lt i a b)]
    change pairCode 9 (e.encode i).code (pairCode 10 (rawEncodeNum f (code a)) (rawEncodeNum f (code b)))=_
    rw [ia,ib,pairCodeExact,pairCodeExact]
    rfl


#print axioms rawEncodeNumExact
end NativeLongAsk.OrderSemantic.OrbitPosition
