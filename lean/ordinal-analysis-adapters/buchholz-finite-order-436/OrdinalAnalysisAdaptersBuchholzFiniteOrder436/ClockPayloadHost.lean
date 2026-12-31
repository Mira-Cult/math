import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.NumericBlocksHost
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
open scoped Classical
namespace FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host
open Aperture.Bridge Aperture.Code Aperture.Batch Aperture.PRA
open OrdinalAnalysis FiniteTrace.ClockNative
open ClassicalBuchholz.DecoratedWordNumeric.Host
variable (K : Codes) (G : Grammar K)
abbrev payloadF (g d : Nat) := (clockHistoryFunctor g d).binarySum (OrderFunctor.constant RelationalOrder.singleton)
abbrev payloadD (g d : Nat) := (clockHistoryDilator g d).binarySum (Capability.Operator.DilatorSpec.constant RelationalOrder.singleton_wf)
abbrev Payload (g d : Nat) := ((payloadF g d).obj (A1 K G)).Carrier

def payloadEncode (g d : Nat) (p : Payload K G g d) : Nat :=
  match p with
  | ⟨⟨false⟩,w⟩=>encode 0 (encodeHistory K G g d w)
  | ⟨⟨true⟩,_⟩=>encode 1 0

theorem payloadValid (g d : Nat) (p : Payload K G g d) :
    at2 ((block g d).valid (rbase K)) 0 (payloadEncode K G g d p)=1 := by
  rcases p with ⟨⟨i⟩,p⟩
  cases i with
  | false =>
    change at2 (validSum (FiniteOrderAnalysis.HenkinDecoratedWords.validPR g d (rbase K)) _) 0 (encode 0 (encodeHistory K G g d p))=1
    rw [validSumNat,ite_eq_left rfl]
    exact historyEncodeValid K G g d p
  | true =>
    change at2 (validSum (FiniteOrderAnalysis.HenkinDecoratedWords.validPR g d (rbase K)) _) 0 (encode 1 0)=1
    rw [validSumNat]
    simp

theorem payloadSupport (g d : Nat) (p : Payload K G g d) (a : Nat) :
    at2 (block g d).support a (payloadEncode K G g d p)=1↔
      ∃ x∈(payloadD g d).support.support (A1 K G) p,x.val=a := by
  rcases p with ⟨⟨i⟩,p⟩
  cases i with
  | false =>
    change at2 (supportSum ClassicalBuchholz.DecoratedWordNumeric.supportPR _) a (encode 0 (encodeHistory K G g d p))=1↔_
    rw [supportSumNat,ite_eq_left rfl]
    exact historyEncodeSupport K G g d p a
  | true =>
    change at2 (supportSum ClassicalBuchholz.DecoratedWordNumeric.supportPR _) a (encode 1 0)=1↔∃ x∈([] : List (A1 K G).Carrier),x.val=a
    rw [supportSumNat]
    simp

theorem payloadBefore (g d : Nat) (p v : Payload K G g d) :
    at3 ((block g d).before (rbase K)) 0 (payloadEncode K G g d p) (payloadEncode K G g d v)=1↔
    ((payloadF g d).obj (A1 K G)).lt p v := by
  rcases p with ⟨⟨i⟩,p⟩
  rcases v with ⟨⟨j⟩,v⟩
  cases i <;> cases j
  · change at3 (beforeSum (FiniteOrderAnalysis.HenkinDecoratedWords.historyPR (rbase K)) _) 0 (encode 0 (encodeHistory K G g d p)) (encode 0 (encodeHistory K G g d v))=1↔_
    rw [beforeSumNat]
    simp only [Nat.lt_irrefl,ite_false,ite_true]
    constructor
    · intro h
      exact PSigma.Lex.right _ ((historyEncodeBefore K G g d p v).mp h)
    · intro h
      cases h with
      | left _ _ h=>exact False.elim (Bool.noConfusion h.2)
      | right _ h=>exact (historyEncodeBefore K G g d p v).mpr h
  · change at3 (beforeSum (FiniteOrderAnalysis.HenkinDecoratedWords.historyPR (rbase K)) _) 0 (encode 0 (encodeHistory K G g d p)) (encode 1 0)=1↔_
    rw [beforeSumNat]
    simp only [Nat.zero_lt_one,ite_true]
    exact ⟨fun _=>PSigma.Lex.left _ _ ⟨rfl,rfl⟩,fun _=>True.intro⟩
  · change at3 (beforeSum (FiniteOrderAnalysis.HenkinDecoratedWords.historyPR (rbase K)) _) 0 (encode 1 0) (encode 0 (encodeHistory K G g d v))=1↔_
    rw [beforeSumNat]
    simp only [Nat.not_lt_zero,ite_false,Nat.reduceEqDiff]
    constructor
    · intro h;contradiction
    · intro h
      cases h with
      | left _ _ h=>exact False.elim (Bool.noConfusion h.1)
  · change at3 (beforeSum (FiniteOrderAnalysis.HenkinDecoratedWords.historyPR (rbase K)) _) 0 (encode 1 0) (encode 1 0)=1↔_
    rw [beforeSumNat]
    simp only [Nat.lt_irrefl,ite_false,ite_true,Nat.reduceEqDiff]
    constructor
    · intro h;contradiction
    · intro h
      cases h with
      | left _ _ h=>exact False.elim (Bool.noConfusion h.1)
      | right _ h=>exact False.elim h

theorem payloadSurj (g d c : Nat) (hv : at2 ((block g d).valid (rbase K)) 0 c=1)
    (hs : ∀ a,at2 (block g d).support a c=1→admitted K a) :
    ∃ p : Payload K G g d,payloadEncode K G g d p=c := by
  let i:Nat:=(decode c).1
  let w:Nat:=(decode c).2
  have e:encode i w=c:=encoded c
  rw [←e] at hv hs
  change at2 (validSum (FiniteOrderAnalysis.HenkinDecoratedWords.validPR g d (rbase K)) _) 0 (encode i w)=1 at hv
  rw [validSumNat] at hv
  by_cases h0:i=0
  · have hv' : at2 (FiniteOrderAnalysis.HenkinDecoratedWords.validPR g d (rbase K)) 0 w=1:=by simpa [h0] using hv
    obtain ⟨p,hp⟩:=historyEncodeSurj K G g d w hv' (fun a ha=>hs a (by
      change at2 (supportSum ClassicalBuchholz.DecoratedWordNumeric.supportPR _) a (encode i w)=1
      rw [supportSumNat,h0,ite_eq_left rfl];exact ha))
    refine ⟨⟨⟨false⟩,p⟩,?_⟩
    change encode 0 (encodeHistory K G g d p)=c
    rw [hp,←h0,e]
  · by_cases h1:i=1
    · have hw:w=0:=by simpa [h0,h1] using hv
      refine ⟨⟨⟨true⟩,⟨()⟩⟩,?_⟩
      change encode 1 0=c
      rw [←h1,←hw,e]
    · have hz:at2 (Codes.empty.valid (rbase K)) 0 w=0:=by
        unfold Codes.empty at2
        rw [oneE]
        unfold at1
        rw [Equations.zero]
        rfl
      by_cases h2:i=2 <;> simp [h0,h1,h2,hz] at hv

#print axioms payloadSurj
#print axioms payloadBefore
end FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host
