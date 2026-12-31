import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.RelativeLabelRealization
import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.ClockCutHost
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

variable (g n : Nat) (K : Codes) (G : Grammar K)

abbrev CutFunctor := extendedFunctor (fixedCutoff g n)
abbrev CutSupport := extendedSupport (fixedCutoff g n) (fixedCutoffDilator g n).support
abbrev CutLabel := ((CutFunctor g n).obj (A1 K G)).Carrier

def combinedEncode (l : CutLabel g n K G) : Nat :=
  match l with
  | .prefix u=>encode 0 (encodeU K G u)
  | .separator=>encode 1 0
  | .tail j=>encode 2 (clockEncode K G g n j)

theorem combinedEncodeValid (l : CutLabel g n K G) :
    at2 ((Codes.combined g n).valid (rbase K)) 0 (combinedEncode g n K G l)=1 := by
  change at2 (validSum (Literal.validPR (rbase K)) ((Codes.clockCut g n).valid (rbase K))) 0 _=1
  cases l with
  | «prefix» u=>
    rw [combinedEncode,validSumNat]
    simpa only [ite_true,eq_self] using uEncodeValid K G u
  | separator=>rw [combinedEncode,validSumNat];simp only [Nat.reduceEqDiff,eq_self,ite_false,ite_true]
  | tail j=>
    rw [combinedEncode,validSumNat]
    simpa only [ite_false,ite_true,Nat.reduceEqDiff] using clockEncodeValid K G g n j

theorem combinedEncodeSupport (l : CutLabel g n K G) (a : Nat) :
    at2 (Codes.combined g n).support a (combinedEncode g n K G l)=1↔
      ∃ x∈(CutSupport g n).support (A1 K G) l,x.val=a := by
  change at2 (supportSum Literal.supportPR (Codes.clockCut g n).support) a _=1↔_
  cases l with
  | «prefix» u=>
    rw [combinedEncode,supportSumNat]
    simpa only [ite_true,eq_self,CutSupport,extendedSupport,Extended.support] using uEncodeSupport K G u a
  | separator=>
    rw [combinedEncode,supportSumNat]
    simp [CutSupport,extendedSupport,Extended.support]
  | tail j=>
    rw [combinedEncode,supportSumNat]
    simpa only [ite_false,ite_true,Nat.reduceEqDiff,CutSupport,extendedSupport,Extended.support] using clockEncodeSupport K G g n j a

theorem combinedEncodeBefore (l m : CutLabel g n K G) :
    at3 ((Codes.combined g n).before (rbase K)) 0
      (combinedEncode g n K G l) (combinedEncode g n K G m)=1↔
      ((CutFunctor g n).obj (A1 K G)).lt l m := by
  change at3 (beforeSum (Literal.labelBeforePR (rbase K)) ((Codes.clockCut g n).before (rbase K))) 0 _ _=1↔_
  change _↔Extended.before ((fixedCutoff g n).obj (A1 K G)).lt l m
  cases l <;> cases m <;>
    simp only [combinedEncode,beforeSumNat,Nat.reduceLT,Nat.reduceEqDiff,Nat.lt_irrefl,ite_true,ite_false,Extended.before,eq_self,Nat.zero_ne_one]
  · exact uEncodeBefore K G _ _
  · exact clockEncodeBefore K G g n _ _

theorem combinedEncodeSurj (t : Nat) (hv : at2 ((Codes.combined g n).valid (rbase K)) 0 t=1)
    (hs : ∀ a,at2 (Codes.combined g n).support a t=1→admitted K a) :
    ∃ l : CutLabel g n K G,combinedEncode g n K G l=t := by
  have e:=encoded t
  generalize ep:decode t=pair at e
  rcases pair with ⟨i,w⟩
  change encode i w=t at e
  rw [←e] at hv hs
  change at2 (validSum (Literal.validPR (rbase K)) ((Codes.clockCut g n).valid (rbase K))) 0 (encode i w)=1 at hv
  rw [validSumNat] at hv
  have hsupport (a : Nat) : at2 (Codes.combined g n).support a (encode i w)=
      if i=0 then at2 Literal.supportPR a w else if i=2 then at2 (Codes.clockCut g n).support a w else 0 :=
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
        have hvalid : at2 ((Codes.clockCut g n).valid (rbase K)) 0 w=1 := by simpa only [Nat.reduceEqDiff,ite_false,ite_true] using hv
        have hchild : ∀ a,at2 (Codes.clockCut g n).support a w=1→admitted K a := by
          intro a ha
          apply hs a
          rw [hsupport,ite_eq_right (by decide),ite_eq_left rfl]
          exact ha
        obtain ⟨j,hj⟩:=clockEncodeSurj K G g n w hvalid hchild
        exact ⟨.tail j,(congrArg (encode 2) hj).trans e⟩
      · simp [z,o,two] at hv

def fixedRawArguments (g n : Nat) (G : Grammar (Codes.combined g n)) :
    RawArguments (Codes.combined g n) G (CutFunctor g n) (CutSupport g n) where
  encode:=combinedEncode g n _ G
  validEncoded:=combinedEncodeValid g n _ G
  supportExact:=combinedEncodeSupport g n _ G
  beforeExact:=combinedEncodeBefore g n _ G
  onto:=combinedEncodeSurj g n _ G

#print axioms fixedRawArguments
end
end FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host
