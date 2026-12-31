import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.ClockPayloadHost
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
open scoped Classical
namespace FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host
open Aperture.Bridge Aperture.Code Aperture.Batch Aperture.PRA
open OrdinalAnalysis FiniteTrace.ClockNative
open ClassicalBuchholz.DecoratedWordNumeric.Host
attribute [local irreducible] admitted before
variable (K : Codes) (G : Grammar K)
abbrev JLabel (g n : Nat) := ((fixedCutoff g n).obj (A1 K G)).Carrier

def clockEncode (g n : Nat) (w : JLabel K G g n) : Nat :=
  match w with
  | ⟨⟨false⟩,x⟩=>encode 0 x.down
  | ⟨⟨true⟩,⟨d,x⟩⟩=>encode 2 (blockCode n d.down (payloadEncode K G g d.down.val x))

theorem clockEncodeValid (g n : Nat) (w : JLabel K G g n) :
    at2 ((Codes.clockCut g n).valid (rbase K)) 0 (clockEncode K G g n w)=1 := by
  rcases w with ⟨⟨b⟩,x⟩
  cases b with
  | false =>
    change at2 (cutValid noSeparator (validSum (Codes.omega.valid (rbase K)) _)) 0 (encode 0 x.down)=1
    rw [cutValidNat,validSumNat]
    simp only [Nat.reduceEqDiff,ite_false,ite_true]
    exact omegaValid _ _ _
  | true =>
    rcases x with ⟨d,x⟩
    change at2 (cutValid noSeparator (validSum (Codes.omega.valid (rbase K)) _)) 0
      (encode 2 (blockCode n d.down (payloadEncode K G g d.down.val x)))=1
    rw [cutValidNat,validSumNat]
    simp only [Nat.reduceEqDiff,ite_false,ite_true]
    rw [blockValid]
    exact payloadValid K G g d.down.val x

theorem clockEncodeSupport (g n : Nat) (w : JLabel K G g n) (a : Nat) :
    at2 (Codes.clockCut g n).support a (clockEncode K G g n w)=1↔
      ∃ x∈(fixedCutoffDilator g n).support.support (A1 K G) w,x.val=a := by
  rcases w with ⟨⟨b⟩,x⟩
  cases b with
  | false =>
    change at2 (supportSum Codes.omega.support _) a (encode 0 x.down)=1↔ ∃ x∈([] : List (A1 K G).Carrier),x.val=a
    rw [supportSumNat,ite_eq_left rfl,omegaSupport]
    simp
  | true =>
    rcases x with ⟨d,x⟩
    change at2 (supportSum Codes.omega.support _) a (encode 2 (blockCode n d.down (payloadEncode K G g d.down.val x)))=1↔_
    rw [supportSumNat]
    simp only [Nat.reduceEqDiff,ite_false,ite_true]
    rw [blockSupport]
    exact payloadSupport K G g d.down.val x a

theorem sigmaCodeLex {I : Type} {F : I→Type} (R : I→I→Prop) (L : ∀ i,F i→F i→Prop)
    (enc : ∀ i,F i→Nat) (Q : I→Nat→Nat→Prop) (exactQ : ∀ i x y,Q i (enc i x) (enc i y)↔L i x y)
    (i j : I) (x : F i) (y : F j) :
    (R i j∨i=j∧Q i (enc i x) (enc j y))↔PSigma.Lex R L ⟨i,x⟩ ⟨j,y⟩ := by
  constructor
  · rintro (h|⟨e,h⟩)
    · exact .left _ _ h
    · subst j
      exact .right _ ((exactQ _ _ _).mp h)
  · intro h
    cases h with
    | left _ _ h => exact .inl h
    | right _ h => exact .inr ⟨rfl,(exactQ _ _ _).mpr h⟩

theorem indexedPayloadBefore (g n : Nat) (d e : ULift.{0,0} (Fin (n+1))) (x : Payload K G g d.down.val) (y : Payload K G g e.down.val) :
    at3 ((Codes.clockBlocks g n).before (rbase K)) 0 (blockCode n d.down (payloadEncode K G g d.down.val x))
       (blockCode n e.down (payloadEncode K G g e.down.val y))=1↔
    PSigma.Lex (RelationalOrder.finite (n+1)).lt (fun i=>((payloadF g i.down.val).obj (A1 K G)).lt)
       ⟨d,x⟩ ⟨e,y⟩ := by
  let Q : ULift.{0,0} (Fin (n+1))→Nat→Nat→Prop := fun i a b=>at3 ((block g i.down.val).before (rbase K)) 0 a b=1
  let en : (i : ULift.{0,0} (Fin (n+1)))→Payload K G g i.down.val→Nat := fun i=>payloadEncode K G g i.down.val
  have h := blockBefore (rbase K) 0 g n d.down e.down (en d x) (en e y)
  have h1 : (d.down=e.down)↔d=e := ⟨ULift.ext,fun h=>congrArg ULift.down h⟩
  have h2 : (d.down.val<e.down.val∨d.down=e.down∧Q d (en d x) (en e y))↔
      (d.down.val<e.down.val∨d=e∧Q d (en d x) (en e y)) := or_congr Iff.rfl (and_congr h1 Iff.rfl)
  have h3 := @sigmaCodeLex (ULift.{0,0} (Fin (n+1))) (fun i=>Payload K G g i.down.val)
    (fun i j=>i.down.val<j.down.val) (fun i=>((payloadF g i.down.val).obj (A1 K G)).lt)
    en Q (fun i=>payloadBefore K G g i.down.val) d e x y
  exact h.trans (h2.trans h3)

theorem clockEncodeBefore (g n : Nat) (w v : JLabel K G g n) :
    at3 ((Codes.clockCut g n).before (rbase K)) 0 (clockEncode K G g n w) (clockEncode K G g n v)=1↔
    ((fixedCutoff g n).obj (A1 K G)).lt w v := by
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
  · rcases v with ⟨d,x⟩
    change at3 (beforeSum (Codes.omega.before (rbase K)) _) 0 (encode 0 w.down)
      (encode 2 (blockCode n d.down (payloadEncode K G g d.down.val x)))=1↔_
    rw [beforeSumNat]
    simp only [Nat.reduceLT,ite_true]
    exact ⟨fun _=>PSigma.Lex.left _ _ ⟨rfl,rfl⟩,fun _=>True.intro⟩
  · rcases w with ⟨d,x⟩
    change at3 (beforeSum (Codes.omega.before (rbase K)) _) 0
      (encode 2 (blockCode n d.down (payloadEncode K G g d.down.val x))) (encode 0 v.down)=1↔_
    rw [beforeSumNat]
    simp only [Nat.reduceLT,Nat.reduceEqDiff,ite_false]
    constructor
    · intro h;contradiction
    · intro h;cases h with
      | left _ _ h=>exact False.elim (Bool.noConfusion h.1)
  · rcases w with ⟨d,x⟩
    rcases v with ⟨e,y⟩
    change at3 (beforeSum (Codes.omega.before (rbase K)) _) 0
      (encode 2 (blockCode n d.down (payloadEncode K G g d.down.val x)))
      (encode 2 (blockCode n e.down (payloadEncode K G g e.down.val y)))=1↔_
    rw [beforeSumNat]
    simp only [Nat.lt_irrefl,Nat.reduceEqDiff,ite_false,ite_true]
    constructor
    · intro h;exact PSigma.Lex.right _ ((indexedPayloadBefore K G g n d e x y).mp h)
    · intro h;cases h with
      | left _ _ h=>exact False.elim (Bool.noConfusion h.1)
      | right _ h=>exact (indexedPayloadBefore K G g n d e x y).mpr h

theorem clockEncodeSurj (g n c : Nat) (hv : at2 ((Codes.clockCut g n).valid (rbase K)) 0 c=1)
    (hs : ∀ a,at2 (Codes.clockCut g n).support a c=1→admitted K a) :
    ∃ p : JLabel K G g n,clockEncode K G g n p=c := by
  let i:Nat:=(decode c).1
  let w:Nat:=(decode c).2
  have e:encode i w=c:=encoded c
  rw [←e] at hv hs
  unfold Codes.clockCut Codes.sum at hv
  rw [cutValidNat,validSumNat] at hv
  by_cases h0:i=0
  · refine ⟨⟨⟨false⟩,⟨w⟩⟩,?_⟩
    change encode 0 w=c
    rw [←h0,e]
  · by_cases h2:i=2
    · have hv' : at2 ((Codes.clockBlocks g n).valid (rbase K)) 0 w=1:=by simpa [h2] using hv
      obtain ⟨d,p,he,hp⟩:=blockSurj (rbase K) 0 g n w hv'
      obtain ⟨x,hx⟩:=payloadSurj K G g d.val p hp (fun a ha=>hs a (by
        change at2 (supportSum Codes.omega.support _) a (encode i w)=1
        rw [supportSumNat,h2]
        simp only [Nat.reduceEqDiff,ite_false,ite_true]
        rw [←he,blockSupport]
        exact ha))
      refine ⟨⟨⟨true⟩,⟨⟨d⟩,x⟩⟩,?_⟩
      change encode 2 (blockCode n d (payloadEncode K G g d.val x))=c
      rw [hx,he,←h2,e]
    · by_cases h1:i=1 <;> simp [h0,h1,h2] at hv

#print axioms clockEncodeBefore
#print axioms clockEncodeSurj
#print axioms clockEncodeSupport
end FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host
