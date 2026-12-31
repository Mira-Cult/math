import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.FlatMasterIndexHost
import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.FlatClockTagHost
import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.ClockCutRecode
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
open scoped Classical
namespace FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host
open Aperture.Bridge Aperture.Code Aperture.Batch Aperture.PRA
open OrdinalAnalysis FiniteTrace.ClockNative
open ClassicalBuchholz.DecoratedWordNumeric.Host
attribute [local irreducible] admitted before masterValid masterRowValid dynamicPayloadValid dynamicHistoryValid dynamicAccept
variable (K : Codes) (G : Grammar K)

abbrev FullMasterLabel := (clockMaster.obj (A1 K G)).Carrier

def fullMasterEncode (w : FullMasterLabel K G) : Nat :=
  match w with
  | ⟨⟨false⟩,x⟩=>encode 0 x.down
  | ⟨⟨true⟩,x⟩=>encode 2 (fullOuterEncode K G (flattenFullMaster K G x))

theorem fullMasterEncodeValid (w : FullMasterLabel K G) :
    at2 (Codes.flatMaster.valid (rbase K)) 0 (fullMasterEncode K G w)=1 := by
  rcases w with ⟨⟨b⟩,x⟩
  cases b with
  | false=>
    change at2 (Codes.flatMaster.valid (rbase K)) 0 (encode 0 x.down)=1
    exact (flatMasterValidEval (rbase K) 0 0 x.down).trans rfl
  | true=>
    rcases x with ⟨⟨d,i⟩,x⟩
    change at2 (Codes.flatMaster.valid (rbase K)) 0
      (encode 2 (encode d.down (encode i.down.val (payloadEncode K G i.down.val (d.down-i.down.val) x))))=1
    let p:=payloadEncode K G i.down.val (d.down-i.down.val) x
    have hi:¬ (d.down < i.down.val):=by have :=i.down.isLt;omega
    exact (flatMasterValidEval (rbase K) 0 2 (encode d.down (encode i.down.val p))).trans
      ((masterValidNat (rbase K) 0 d.down i.down.val p).trans ((ite_eq_right hi).trans (payloadValid K G _ _ x)))

theorem fullMasterEncodeSupport (w : FullMasterLabel K G) (a : Nat) :
    at2 Codes.flatMaster.support a (fullMasterEncode K G w)=1↔
      ∃ x∈clockMasterDilator.support.support (A1 K G) w,x.val=a := by
  rcases w with ⟨⟨b⟩,x⟩
  cases b with
  | false =>
    change at2 Codes.flatMaster.support a (encode 0 x.down)=1↔ ∃ x∈([] : List (A1 K G).Carrier),x.val=a
    rw [flatMasterSupportEval a 0 x.down]
    simp only [Nat.reduceEqDiff,ite_false,Nat.zero_ne_one,List.not_mem_nil,false_and,exists_false]
  | true =>
    rcases x with ⟨⟨d,i⟩,x⟩
    change at2 Codes.flatMaster.support a
      (encode 2 (encode d.down (encode i.down.val (payloadEncode K G i.down.val (d.down-i.down.val) x))))=1↔_
    let p:=payloadEncode K G i.down.val (d.down-i.down.val) x
    have eq := (flatMasterSupportEval a 2 (encode d.down (encode i.down.val p))).trans
      ((indexSupportNat (indexSupport Codes.flatPayload.support) a d.down (encode i.down.val p)).trans
      (indexSupportNat Codes.flatPayload.support a i.down.val p))
    exact (Iff.of_eq (congrArg (fun z:Nat=>z=1) eq)).trans (payloadSupport K G _ _ x a)

theorem fullMasterEncodeBefore (w v : FullMasterLabel K G) :
    at3 (Codes.flatMaster.before (rbase K)) 0 (fullMasterEncode K G w) (fullMasterEncode K G v)=1↔
    (clockMaster.obj (A1 K G)).lt w v := by
  rcases w with ⟨⟨b⟩,w⟩
  rcases v with ⟨⟨c⟩,v⟩
  cases b <;> cases c
  · change at3 (beforeSum (Codes.omega.before (rbase K)) _) 0 (encode 0 w.down) (encode 0 v.down)=1↔_
    rw [beforeSumNat]
    simp only [Nat.lt_irrefl,ite_false,ite_true]
    rw [omegaBefore]
    constructor
    · intro h;exact PSigma.Lex.right _ h
    · intro h;cases h with
      | left _ _ h=>exact False.elim (Bool.noConfusion h.2)
      | right _ h=>exact h
  · change at3 (beforeSum (Codes.omega.before (rbase K)) _) 0 (encode 0 w.down)
      (encode 2 (fullOuterEncode K G (flattenFullMaster K G v)))=1↔_
    rw [beforeSumNat]
    simp only [Nat.reduceLT,ite_true]
    exact ⟨fun _=>PSigma.Lex.left _ _ ⟨rfl,rfl⟩,fun _=>True.intro⟩
  · change at3 (beforeSum (Codes.omega.before (rbase K)) _) 0
      (encode 2 (fullOuterEncode K G (flattenFullMaster K G w))) (encode 0 v.down)=1↔_
    rw [beforeSumNat]
    simp only [Nat.reduceLT,Nat.reduceEqDiff,ite_false]
    constructor
    · intro h;contradiction
    · intro h;cases h with
      | left _ _ h=>exact False.elim (Bool.noConfusion h.1)
  · change at3 (beforeSum (Codes.omega.before (rbase K)) _) 0
      (encode 2 (fullOuterEncode K G (flattenFullMaster K G w)))
      (encode 2 (fullOuterEncode K G (flattenFullMaster K G v)))=1↔_
    rw [beforeSumNat]
    simp only [Nat.lt_irrefl,Nat.reduceEqDiff,ite_false,ite_true]
    have e := (fullOuterBefore K G (flattenFullMaster K G w) (flattenFullMaster K G v)).trans
      (fullMasterOrder K G w v)
    constructor
    · intro h;exact PSigma.Lex.right _ (e.mp h)
    · intro h;cases h with
      | left _ _ h=>exact False.elim (Bool.noConfusion h.1)
      | right _ h=>exact e.mpr h

def flattenMasterCut (n c : Nat) : Option Nat :=
  let i:=(decode c).1
  let w:=(decode c).2
  if i=0 then some c else if i=2 then do
    let (d,z)←blockDecode n w
    let (g,p)←blockDecode d.val z
    pure (encode 2 (encode d.val (encode g.val p)))
  else none

theorem flattenMasterExact (n : Nat) (x : MasterLabel K G n) :
    flattenMasterCut n (masterEncode K G n x)=
      some (fullMasterEncode K G (((masterToFull n).component (A1 K G)).embed x)) := by
  rcases x with ⟨⟨b⟩,x⟩
  cases b with
  | false=>
    change flattenMasterCut n (encode 0 x.down)=some (encode 0 x.down)
    unfold flattenMasterCut
    rw [decoded];rfl
  | true=>
    rcases x with ⟨⟨d,i⟩,x⟩
    change flattenMasterCut n (encode 2 (blockCode n d.down (blockCode d.down.val i.down
      (payloadEncode K G i.down.val (d.down.val-i.down.val) x))))=
      some (encode 2 (encode d.down.val (encode i.down.val (payloadEncode K G i.down.val (d.down.val-i.down.val) x))))
    unfold flattenMasterCut
    rw [decoded]
    simp only [Nat.reduceEqDiff,ite_false,ite_true,blockDecodeEncode,Option.bind_some]
    change (do let q ← blockDecode d.down.val (blockCode d.down.val i.down (payloadEncode K G i.down.val (d.down.val-i.down.val) x)); pure (encode 2 (encode d.down.val (encode q.1.val q.2)))) = _
    rw [blockDecodeEncode]
    rfl

#print axioms fullMasterEncodeValid
#print axioms fullMasterEncodeSupport
#print axioms fullMasterEncodeBefore
#print axioms flattenMasterExact
end FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host

