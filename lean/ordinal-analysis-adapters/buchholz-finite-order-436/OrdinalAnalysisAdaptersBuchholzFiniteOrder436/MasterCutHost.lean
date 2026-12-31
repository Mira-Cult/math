import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.MasterOuterHost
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
abbrev MasterLabel (N : Nat) := ((masterCutoff N).obj (A1 K G)).Carrier

def masterEncode (N : Nat) (w : MasterLabel K G N) : Nat :=
  match w with
  | ⟨⟨false⟩,x⟩=>encode 0 x.down
  | ⟨⟨true⟩,x⟩=>encode 2 (outerEncode K G N (flattenMasterBlock K G N x))

theorem masterEncodeValid (N : Nat) (w : MasterLabel K G N) :
    at2 ((Codes.masterCut N).valid (rbase K)) 0 (masterEncode K G N w)=1 := by
  rcases w with ⟨⟨b⟩,x⟩
  cases b with
  | false =>
    change at2 (cutValid noSeparator (validSum (Codes.omega.valid (rbase K)) _)) 0 (encode 0 x.down)=1
    rw [cutValidNat,validSumNat]
    simp only [Nat.reduceEqDiff,ite_false,ite_true]
    exact omegaValid _ _ _
  | true =>
    change at2 (cutValid noSeparator (validSum (Codes.omega.valid (rbase K)) _)) 0
      (encode 2 (outerEncode K G N (flattenMasterBlock K G N x)))=1
    rw [cutValidNat,validSumNat]
    simp only [Nat.reduceEqDiff,ite_false,ite_true]
    exact outerValid K G N _

theorem masterEncodeSupport (N : Nat) (w : MasterLabel K G N) (a : Nat) :
    at2 (Codes.masterCut N).support a (masterEncode K G N w)=1↔
      ∃ x∈(masterCutoffDilator N).support.support (A1 K G) w,x.val=a := by
  rcases w with ⟨⟨b⟩,x⟩
  cases b with
  | false =>
    change at2 (supportSum Codes.omega.support _) a (encode 0 x.down)=1↔ ∃ x∈([] : List (A1 K G).Carrier),x.val=a
    rw [supportSumNat,ite_eq_left rfl,omegaSupport]
    simp
  | true =>
    change at2 (supportSum Codes.omega.support _) a (encode 2 (outerEncode K G N (flattenMasterBlock K G N x)))=1↔_
    rw [supportSumNat]
    simp only [Nat.reduceEqDiff,ite_false,ite_true]
    exact outerSupport K G N _ a

theorem masterEncodeBefore (N : Nat) (w v : MasterLabel K G N) :
    at3 ((Codes.masterCut N).before (rbase K)) 0 (masterEncode K G N w) (masterEncode K G N v)=1↔
    ((masterCutoff N).obj (A1 K G)).lt w v := by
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
      (encode 2 (outerEncode K G N (flattenMasterBlock K G N v)))=1↔_
    rw [beforeSumNat]
    simp only [Nat.reduceLT,ite_true]
    exact ⟨fun _=>PSigma.Lex.left _ _ ⟨rfl,rfl⟩,fun _=>True.intro⟩
  · change at3 (beforeSum (Codes.omega.before (rbase K)) _) 0
      (encode 2 (outerEncode K G N (flattenMasterBlock K G N w))) (encode 0 v.down)=1↔_
    rw [beforeSumNat]
    simp only [Nat.reduceLT,Nat.reduceEqDiff,ite_false]
    constructor
    · intro h;contradiction
    · intro h;cases h with
      | left _ _ h=>exact False.elim (Bool.noConfusion h.1)
  · change at3 (beforeSum (Codes.omega.before (rbase K)) _) 0
      (encode 2 (outerEncode K G N (flattenMasterBlock K G N w)))
      (encode 2 (outerEncode K G N (flattenMasterBlock K G N v)))=1↔_
    rw [beforeSumNat]
    simp only [Nat.lt_irrefl,Nat.reduceEqDiff,ite_false,ite_true]
    have e := (outerBefore K G N (flattenMasterBlock K G N w) (flattenMasterBlock K G N v)).trans
      (flattenMasterOrder K G N w v)
    constructor
    · intro h;exact PSigma.Lex.right _ (e.mp h)
    · intro h;cases h with
      | left _ _ h=>exact False.elim (Bool.noConfusion h.1)
      | right _ h=>exact e.mpr h

theorem masterEncodeSurj (N c : Nat) (hv : at2 ((Codes.masterCut N).valid (rbase K)) 0 c=1)
    (hs : ∀ a,at2 (Codes.masterCut N).support a c=1→admitted K a) :
    ∃ p : MasterLabel K G N,masterEncode K G N p=c := by
  let i:Nat:=(decode c).1
  let w:Nat:=(decode c).2
  have e:encode i w=c:=encoded c
  rw [←e] at hv hs
  unfold Codes.masterCut Codes.sum at hv
  rw [cutValidNat,validSumNat] at hv
  by_cases h0:i=0
  · refine ⟨⟨⟨false⟩,⟨w⟩⟩,?_⟩
    change encode 0 w=c
    rw [←h0,e]
  · by_cases h2:i=2
    · have hv' : at2 ((Codes.masterBlocks N).valid (rbase K)) 0 w=1:=by simpa [h2] using hv
      obtain ⟨x,hx⟩:=outerSurj K G N w hv' (fun a ha=>hs a (by
        change at2 (supportSum Codes.omega.support _) a (encode i w)=1
        rw [supportSumNat,h2]
        simp only [Nat.reduceEqDiff,ite_false,ite_true]
        exact ha))
      refine ⟨⟨⟨true⟩,unflattenMasterBlock K G N x⟩,?_⟩
      change encode 2 (outerEncode K G N x)=c
      rw [hx,←h2,e]
    · by_cases h1:i=1 <;> simp [h0,h1,h2] at hv

#print axioms masterEncodeBefore
#print axioms masterEncodeSurj
#print axioms masterEncodeSupport
end FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host

