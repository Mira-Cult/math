import OrdinalAnalysisAdaptersArithmetic436.PrimitiveRecursiveABI
import FiniteOrderCollapsingArithmetic.ClockNativeIsomorphism
import FiniteOrderCollapsingArithmetic.ClockNativeBits

namespace OrdinalAnalysisAdaptersCollapseArithmetic436.ClockNativeDecision
open Aperture.Bridge Aperture.PRA Aperture.Code
open Aperture.Graded.PrimitiveDescent.Index
open OrdinalAnalysis
open OrdinalAnalysisAdaptersArithmetic436.PrimitiveRecursive
open FiniteTrace.ClockNative.Raw
open FiniteTrace.ClockNative.Parity

/-- Unchanged binary strict order, read from an ordinary Cantor-pair
input. The compiled syntax is a literal PR term. -/
def strictUnary : PR 1 :=
  two strictCode (one first (.proj 0)) (one second (.proj 0))

theorem legal_denote (n : Nat) :
    abi.denote (serialFast legalCode) n = at1 legalCode n := denote_fastSerial _ _

theorem strict_denote (n : Nat) :
    abi.denote (serialFast strictUnary) n =
      at2 strictCode (Aperture.Batch.decodeFast n).1 (Aperture.Batch.decodeFast n).2 := by
  rw [denote_fastSerial]
  unfold unary strictUnary
  rw [runTwo,runOne,runOne]
  change at2 strictCode (unary first n) (unary second n) = _
  rw [runFirst,runSecond,Aperture.Batch.decodeFast_eq]

theorem strict_true (a b : Nat) :
    at2 strictCode a b=1 ↔
      at1 legalCode a=1 ∧ at1 legalCode b=1 ∧ at2 compareCode a b=1 := by
  unfold at2 strictCode
  simp only [Exec.eqvE,oneE,twoE,Equations.proj,push,Fin.cases_zero,
    show (1:Fin 2) = Fin.succ 0 from rfl,Fin.cases_succ,eqv_nat]
  change ((if at1 legalCode a=1 then (if at1 legalCode b=1 then (if at2 compareCode a b=1 then (1:Nat) else 0) else 0) else 0)=1) ↔ _
  by_cases ha : at1 legalCode a=1 <;> by_cases hb : at1 legalCode b=1 <;>
    by_cases hc : at2 compareCode a b=1 <;> simp [ha,hb,hc] <;> assumption

/-- Exact all-input decision capability for the *actual* raw code.
The ordinary serial checker and evaluator accept the same PR source
programs that the object-PRA theorem uses. -/
def rawArithmeticDecision :
    Capability.Realization.RawArithmeticDecision numericOrder naturalEncoding abi pairDecode where
  legalIndex := serialFast legalCode
  compareIndex := serialFast strictUnary
  legalCheck := OrdinalAnalysisAdaptersArithmetic436.PrimitiveRecursive.check_fastSerial legalCode
  compareCheck := OrdinalAnalysisAdaptersArithmetic436.PrimitiveRecursive.check_fastSerial strictUnary
  legalBit n := by
    rw [legal_denote]
    exact legalCode_bit n
  compareBit n := by
    rw [strict_denote]
    exact strictCode_bit _ _
  legalExact n := by
    rw [legal_denote]
    simp [rawLegal,naturalEncoding,numericOrder]
  compareExact n := by
    rw [strict_denote]
    simp only [pairDecode,rawBefore,naturalEncoding,numericOrder,Option.some.injEq]
    constructor
    · intro h
      have e := strict_true _ _ |>.mp h
      exact ⟨_,_,rfl,_,_,rfl,rfl,e.1,e.2.1,h⟩
    · rintro ⟨a,b,hab,c,d,rfl,rfl,_,_,h⟩
      have ha := congrArg Prod.fst hab
      have hb := congrArg Prod.snd hab
      exact ha.symm ▸ hb.symm ▸ h

#print axioms rawArithmeticDecision
end OrdinalAnalysisAdaptersCollapseArithmetic436.ClockNativeDecision
