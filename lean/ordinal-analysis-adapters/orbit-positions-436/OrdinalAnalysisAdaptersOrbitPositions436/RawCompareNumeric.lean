import OrdinalAnalysisAdaptersOrbitPositions436.RecursiveOperators
import OrdinalAnalysisAdaptersOrbitPositions436.RawNumericEncode
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000
set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false
namespace NativeLongAsk.OrderSemantic.OrbitPosition
open ParameterFreeReaders.Buchholz (code uncode code_uncode uncode_code code_arg_lt code_tail_lt pair_strict)
open Aperture.Batch (decoded encoded)
open Aperture.Bridge Aperture.Code

def rawBeforeStep (f:Nat→Nat→Bool)(n:Nat)(l:List Bool):Bool:=
  let a:=(dec n).1
  let b:=(dec n).2
  if a=0 then b≠0 else if b=0 then false else
  f (rawTag a) (rawTag b)||(decide (rawTag a=rawTag b)&&
    (prev false n l (enc (rawLeft a) (rawLeft b))||
      (decide (rawLeft a=rawLeft b)&&prev false n l (enc (rawRight a) (rawRight b)))))

def rawBeforeNum (f:Nat→Nat→Bool)(a b:Nat):Bool:=tableAt (rawBeforeStep f) (enc a b)

theorem rawBeforeStepComp {f:Nat→Nat→Bool}(hf:Computable₂ f):
    Computable₂ (rawBeforeStep f):=by
  let ac:(Nat×List Bool)→Nat:=fun p=>(dec p.1).1
  let bc:(Nat×List Bool)→Nat:=fun p=>(dec p.1).2
  have ha:Computable ac:=fstComp.comp Computable.fst
  have hb:Computable bc:=sndComp.comp Computable.fst
  have hia:=rawTagComp.comp ha
  have hib:=rawTagComp.comp hb
  have hla:=rawLeftComp.comp ha
  have hlb:=rawLeftComp.comp hb
  have hra:=rawRightComp.comp ha
  have hrb:=rawRightComp.comp hb
  exact (ifComp (boolEqComp ha (Computable.const 0)) (boolNotComp (boolEqComp hb (Computable.const 0)))
    (ifComp (boolEqComp hb (Computable.const 0)) (Computable.const false)
      (boolOrComp (hf.comp hia hib) (boolAndComp (boolEqComp hia hib)
        (boolOrComp (prevComp false Computable.fst Computable.snd (encComp.comp hla hlb))
          (boolAndComp (boolEqComp hla hlb) (prevComp false Computable.fst Computable.snd (encComp.comp hra hrb)))))))).to₂.of_eq
    (fun p=>by
      rcases p with ⟨n,l⟩
      by_cases a:(dec n).1=0 <;>by_cases b:(dec n).2=0 <;>simp [rawBeforeStep,ac,bc,a,b])

theorem rawBeforeNumComp {f:Nat→Nat→Bool}(hf:Computable₂ f):Computable₂ (rawBeforeNum f):=
  ((tableAtComp (rawBeforeStepComp hf)).comp encComp).to₂

theorem rawBeforeNumExact (I:Index)(a b:RawTerm):
    rawBeforeNum I.before (code a) (code b)=rawBefore I a b:=by
  induction a generalizing b with
  | zero=>cases b <;>simp [rawBeforeNum,tableAt,rawBeforeStep,ParameterFreeReaders.Buchholz.code,decoded,rawBefore]
  | cons i a t ia it=>
    cases b with
    | zero=>simp [rawBeforeNum,tableAt,rawBeforeStep,ParameterFreeReaders.Buchholz.code,decoded,rawBefore]
    | cons j b u=>
      unfold rawBeforeNum tableAt rawBeforeStep
      simp only [decoded,show code (.cons i a t)≠0 from by simp [ParameterFreeReaders.Buchholz.code],
        show code (.cons j b u)≠0 from by simp [ParameterFreeReaders.Buchholz.code],ite_false,
        rawTagCode,rawLeftCode,rawRightCode]
      rw [prevTable _ _ _ _ (pair_strict (code_arg_lt ..) (code_arg_lt ..)),
        prevTable _ _ _ _ (pair_strict (code_tail_lt ..) (code_tail_lt ..))]
      change (I.before i j||(decide (i=j)&&(rawBeforeNum I.before (code a) (code b)||
        (decide (code a=code b)&&rawBeforeNum I.before (code t) (code u)))))=_
      rw [ia,it]
      have h:code a=code b↔a=b:=⟨fun e=>by rw [←uncode_code a,←uncode_code b,e],fun e=>congrArg ParameterFreeReaders.Buchholz.code e⟩
      simp [rawBefore,h]

theorem rawBeforeNumExactAll (I:Index)(a b:Nat):
    rawBeforeNum I.before a b=rawBefore I (uncode a) (uncode b):=by
  rw [←code_uncode a,←code_uncode b,rawBeforeNumExact]
  simp only [uncode_code]


end NativeLongAsk.OrderSemantic.OrbitPosition
