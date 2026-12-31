import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.RelativeLabelRealization
import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.NumericSumHost
import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.NumericBHSyntax
import OrdinalAnalysisAdaptersBuchholzMathlib436.UFunctor
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
namespace FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host
open OrdinalAnalysis OrdinalAnalysis.BuchholzTail
open FiniteTrace.ClockNative
open ClassicalBuchholz.URemainder ClassicalBuchholz.RelativeWordHost
open ClassicalBuchholz.DecoratedWordNumeric.Host (A1 rbase)
open Aperture.Bridge Aperture.Batch Aperture.Code Aperture.PRA
noncomputable section
attribute [local irreducible] admitted

variable (K : Codes) (G : Grammar K) (C : Codes) (F : OrderFunctor.{0})
  (S : Capability.Operator.FiniteSupport F)

/-- Exact finite-support argument codec on a single shared numerical base.
The tail is genuinely independent of its use in a prefixed collapse. -/
structure TailCodec where
  encode : (F.obj (A1 K G)).Carrier→Nat
  validEncoded : ∀ l, at2 (C.valid (rbase K)) 0 (encode l)=1
  supportExact : ∀ l a,at2 C.support a (encode l)=1↔∃ x∈S.support (A1 K G) l,x.val=a
  beforeExact : ∀ l m,at3 (C.before (rbase K)) 0 (encode l) (encode m)=1↔(F.obj (A1 K G)).lt l m
  onto : ∀ t,at2 (C.valid (rbase K)) 0 t=1→(∀ a,at2 C.support a t=1→admitted K a)→∃ l,encode l=t

variable (T : TailCodec K G C F S)

abbrev PrefLabel := ((extendedFunctor F).obj (A1 K G)).Carrier

def prefEncode (l : PrefLabel K G F) : Nat :=
  match l with
  | .prefix u=>encode 0 (encodeU K G u)
  | .separator=>encode 1 0
  | .tail j=>encode 2 (T.encode j)

theorem prefEncodeValid (l : PrefLabel K G F) :
    at2 ((Codes.prefixed Codes.U C).valid (rbase K)) 0 (prefEncode K G C F S T l)=1 := by
  change at2 (validSum (Literal.validPR (rbase K)) ((C).valid (rbase K))) 0 _=1
  cases l with
  | «prefix» u=>
    rw [prefEncode,validSumNat]
    simpa only [ite_true,eq_self] using uEncodeValid K G u
  | separator=>rw [prefEncode,validSumNat];simp only [Nat.reduceEqDiff,eq_self,ite_false,ite_true]
  | tail j=>
    rw [prefEncode,validSumNat]
    simpa only [ite_false,ite_true,Nat.reduceEqDiff] using T.validEncoded j

theorem prefEncodeSupport (l : PrefLabel K G F) (a : Nat) :
    at2 (Codes.prefixed Codes.U C).support a (prefEncode K G C F S T l)=1↔
      ∃ x∈(extendedSupport F S).support (A1 K G) l,x.val=a := by
  change at2 (supportSum Literal.supportPR (C).support) a _=1↔_
  cases l with
  | «prefix» u=>
    rw [prefEncode,supportSumNat]
    simpa only [ite_true,eq_self,extendedSupport,Extended.support] using uEncodeSupport K G u a
  | separator=>
    rw [prefEncode,supportSumNat]
    simp [extendedSupport,Extended.support]
  | tail j=>
    rw [prefEncode,supportSumNat]
    simpa only [ite_false,ite_true,Nat.reduceEqDiff,extendedSupport,Extended.support] using T.supportExact j a

theorem prefEncodeBefore (l m : PrefLabel K G F) :
    at3 ((Codes.prefixed Codes.U C).before (rbase K)) 0
      (prefEncode K G C F S T l) (prefEncode K G C F S T m)=1↔
      ((extendedFunctor F).obj (A1 K G)).lt l m := by
  change at3 (beforeSum (Literal.labelBeforePR (rbase K)) ((C).before (rbase K))) 0 _ _=1↔_
  change _↔Extended.before ((F).obj (A1 K G)).lt l m
  cases l <;> cases m <;>
    simp only [prefEncode,beforeSumNat,Nat.reduceLT,Nat.reduceEqDiff,Nat.lt_irrefl,ite_true,ite_false,Extended.before,eq_self,Nat.zero_ne_one]
  · exact uEncodeBefore K G _ _
  · exact T.beforeExact _ _

theorem prefEncodeSurj (t : Nat) (hv : at2 ((Codes.prefixed Codes.U C).valid (rbase K)) 0 t=1)
    (hs : ∀ a,at2 (Codes.prefixed Codes.U C).support a t=1→admitted K a) :
    ∃ l : PrefLabel K G F,prefEncode K G C F S T l=t := by
  have e:=encoded t
  generalize ep:decode t=pair at e
  rcases pair with ⟨i,w⟩
  change encode i w=t at e
  rw [←e] at hv hs
  change at2 (validSum (Literal.validPR (rbase K)) ((C).valid (rbase K))) 0 (encode i w)=1 at hv
  rw [validSumNat] at hv
  have hsupport (a : Nat) : at2 (Codes.prefixed Codes.U C).support a (encode i w)=
      if i=0 then at2 Literal.supportPR a w else if i=2 then at2 (C).support a w else 0 :=
    supportSumNat _ _ _ _ _
  by_cases z:i=0
  · subst i
    have hvalid : at2 (Literal.validPR (rbase K)) 0 w=1 := by simpa only [ite_true,eq_self] using hv
    have hchild : ∀ a,at2 Literal.supportPR a w=1→admitted K a := by
      intro a ha
      apply hs a
      rw [hsupport,ite_eq_left rfl]
      exact ha
    obtain ⟨u,hu⟩:=uEncodeSurj K G w hvalid hchild
    exact ⟨.prefix u,(congrArg (encode 0) hu).trans e⟩
  · by_cases o:i=1
    · subst i
      by_cases hw:w=0
      · subst w
        exact ⟨.separator,e⟩
      · simp [hw] at hv
    · by_cases two:i=2
      · subst i
        have hvalid : at2 ((C).valid (rbase K)) 0 w=1 := by simpa only [Nat.reduceEqDiff,ite_false,ite_true] using hv
        have hchild : ∀ a,at2 (C).support a w=1→admitted K a := by
          intro a ha
          apply hs a
          rw [hsupport,ite_eq_right (by decide),ite_eq_left rfl]
          exact ha
        obtain ⟨j,hj⟩:=T.onto w hvalid hchild
        exact ⟨.tail j,(congrArg (encode 2) hj).trans e⟩
      · simp [z,o,two] at hv

def prefixedRawArguments (C : Codes) (F : OrderFunctor.{0})
    (S : Capability.Operator.FiniteSupport F) (G : Grammar (Codes.prefixed Codes.U C))
    (T : TailCodec (Codes.prefixed Codes.U C) G C F S) :
    RawArguments (Codes.prefixed Codes.U C) G (extendedFunctor F) (extendedSupport F S) where
  encode:=prefEncode _ G C F S T
  validEncoded:=prefEncodeValid _ G C F S T
  supportExact:=prefEncodeSupport _ G C F S T
  beforeExact:=prefEncodeBefore _ G C F S T
  onto:=prefEncodeSurj _ G C F S T

#print axioms prefixedRawArguments
end
end FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host
