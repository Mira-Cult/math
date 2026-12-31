import OrdinalAnalysisAdaptersOrbitPositions436.RawNumericDecode
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000
set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false
namespace NativeLongAsk.OrderSemantic.OrbitPosition
open ParameterFreeReaders.Buchholz (code uncode code_uncode uncode_code code_arg_lt code_tail_lt pair_strict)
open Aperture.Batch (decoded encoded)
open Aperture.Bridge Aperture.Code

def collapseDecodeNum (f:Nat→Option Nat)(n:Nat):Option Nat:=
  if n=atomCode 7 then some 0
  else if !isAtomCode n&&decide (keyNumber n=6)&&decide (keyRight n=atomCode 0) then
    (rawDecodeNum f (keyLeft n)).map Nat.succ
  else none

theorem collapseDecodeNumComp {f:Nat→Option Nat}(hf:Computable f):Computable (collapseDecodeNum f):=by
  have branch:Computable (fun n:Nat=>if !isAtomCode n&&decide (keyNumber n=6)&&decide (keyRight n=atomCode 0) then
      (rawDecodeNum f (keyLeft n)).map Nat.succ else none):=by
    apply ifComp
    · exact boolAndComp (boolAndComp (boolNotComp isAtomComp) (boolEqComp keyNumberComp (Computable.const 6)))
        (boolEqComp keyRightComp (Computable.const _))
    · exact Computable.option_map ((rawDecodeNumComp hf).comp keyLeftComp) (succComp.comp Computable.snd).to₂
    · exact Computable.const none
  exact (ifComp (boolEqComp Computable.id (Computable.const (atomCode 7))) (Computable.const (some 0)) branch).of_eq
    (fun n=>by by_cases h:n=atomCode 7 <;>simp [collapseDecodeNum,h])

theorem collapseDecodeNumExact {I:Index}{e:Encoding I}(E:Effective e)(p:Key):
    collapseDecodeNum E.rawDecode p.code=collapseDecode e p:=by
  cases p with
  | atom n=>
    rw [collapseDecodeNum,←atomCodeExact]
    by_cases h:n=7
    · subst n;rw [ite_eq_left rfl,collapseDecode.eq_1]
    · have q:atomCode n≠atomCode 7:=by
        intro a;have z:Key.atom n=Key.atom 7:=Key.codeInj (by simpa only [atomCodeExact] using a)
        cases z;exact h rfl
      rw [ite_eq_right q,collapseDecode.eq_3 e (.atom n)
        (by intro q;cases q;exact h rfl) (by intro a q;cases q)]
      simp only [isAtomAtom,Bool.not_true,Bool.false_and,Bool.false_eq_true,ite_false]
  | pair n a b=>
    have q:pairCode n a.code b.code≠atomCode 7:=by
      intro h
      have z:Key.pair n a b=Key.atom 7:=Key.codeInj (by simpa only [pairCodeExact,atomCodeExact] using h)
      cases z
    rw [collapseDecodeNum,←pairCodeExact,ite_eq_right q]
    simp only [isAtomPair,Bool.not_false,Bool.true_and,keyNumberPair,keyLeftPair,keyRightPair,atomCodeExact]
    have k:b.code=(Key.atom 0).code↔b=Key.atom 0:=⟨Key.codeInj,fun h=>congrArg Key.code h⟩
    simp only [k]
    by_cases h:n=6
    · subst n
      by_cases hb:b=Key.atom 0
      · subst b
        simp only [decide_true,Bool.and_self,ite_true,rawDecodeNumExact E,Option.map_map,collapseDecode.eq_2]
        rfl
      · rw [collapseDecode.eq_3 e (.pair 6 a b) (by intro q;cases q)
          (by intro c q;cases q;exact hb rfl)]
        simp [hb]
    · rw [collapseDecode.eq_3 e (.pair n a b) (by intro q;cases q)
        (by intro c q;cases q;exact h rfl)]
      simp [h]

def collapseEffective {I:Index}{e:Encoding I}(E:Effective e):Effective (collapseEncoding e) where
  rawDecode:=collapseDecodeNum E.rawDecode
  exactDecode:=collapseDecodeNumExact E
  decodeComp:=collapseDecodeNumComp E.decodeComp
  encodeComp:=by
    change Computable (fun n=>(collapseEncode e n).code)
    apply (ifComp (boolEqComp Computable.id (Computable.const 0)) (Computable.const (atomCode 7))
      (pairComp (Computable.const 6) ((rawEncodeNumComp E.encodeComp).comp predComp) (Computable.const (atomCode 0)))).of_eq
    intro n
    by_cases h:n=0
    · simp [h,collapseEncode,CTop,atomCodeExact]
    · simp only [id_eq,h,decide_false,ite_false,collapseEncode,C]
      have eq:=rawEncodeNumExact e (ParameterFreeReaders.Buchholz.uncode (n-1))
      rw [ParameterFreeReaders.Buchholz.code_uncode] at eq
      simp only [Bool.false_eq_true,ite_false,eq,atomCodeExact,pairCodeExact]


#print axioms collapseEffective
end NativeLongAsk.OrderSemantic.OrbitPosition
