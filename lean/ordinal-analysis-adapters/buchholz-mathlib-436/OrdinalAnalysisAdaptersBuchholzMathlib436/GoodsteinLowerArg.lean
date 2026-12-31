import OrdinalAnalysisAdaptersBuchholzMathlib436.GoodsteinWordSupport
set_option autoImplicit false
namespace OrdinalAnalysis.HereditaryGoodstein
open Ordinal Set ParameterFreeReaders.Buchholz ParameterFreeReaders.Buchholz.Relative
noncomputable section
variable {o : Ordinal.{0}} (C : GCollapse o)
attribute [local instance] Classical.propDecidable
def lowProposed (a : CutArg 1) (rec : ∀ b,cutLT b a→Set.Iio o) : Word (Set.Iio o) :=
  ParameterFreeReaders.Buchholz.Relative.map (fun b=>if h : cutLT b a then rec b h else reserve C) (sourceWord a)
def lowValue : CutArg 1→Set.Iio o :=
  (cutWF 1).fix fun a rec =>
    let w:=lowProposed C a rec
    if h : ParameterFreeReaders.Buchholz.Relative.Legal 1 (fun x y : Set.Iio o=>x.val<y.val) w then wordTheta C ⟨w,h⟩ else reserve C

theorem lowValueEq (a : CutArg 1)
    (h : ParameterFreeReaders.Buchholz.Relative.Legal 1 (fun x y : Set.Iio o=>x.val<y.val)
      (ParameterFreeReaders.Buchholz.Relative.map (lowValue C) (sourceWord a))) :
    lowValue C a=wordTheta C ⟨ParameterFreeReaders.Buchholz.Relative.map (lowValue C) (sourceWord a),h⟩ := by
  conv => lhs; unfold lowValue;rw [WellFounded.fix_eq]
  have e : lowProposed C a (fun b _=>lowValue C b)=ParameterFreeReaders.Buchholz.Relative.map (lowValue C) (sourceWord a) := by
    unfold lowProposed
    apply map_congr_support
    intro x hx
    rw [dite_eq_left (sourceSupportPred hx)]
  change (if hg : ParameterFreeReaders.Buchholz.Relative.Legal 1 (fun x y : Set.Iio o=>x.val<y.val)
    (lowProposed C a (fun b _=>lowValue C b)) then wordTheta C ⟨_,hg⟩ else reserve C)=_
  simp only [e,dite_eq_left h]

theorem lowValueStrict : ∀ a b : CutArg 1, cutLT a b → (lowValue C a).val<(lowValue C b).val := by
  have step : ∀ b : CutArg 1, ∀ a : CutArg 1, cutLT a b →
      (lowValue C a).val<(lowValue C b).val := by
    intro b
    induction b using (cutWF 1).induction with
    | h b ih =>
      have legalLocal (t : CutArg 1) (ht : t=b ∨ cutLT t b) :
          ParameterFreeReaders.Buchholz.Relative.Legal 1 (fun x y : Set.Iio o=>x.val<y.val)
            (ParameterFreeReaders.Buchholz.Relative.map (lowValue C) (sourceWord t)) := by
        apply map_legal_local _ (sourceWordLegal t)
        intro x hx y hy hxy
        have hyb : cutLT y b := by
          rcases ht with rfl|h
          · exact sourceSupportPred hy
          · exact trans (sourceSupportPred hy) h
        exact ih y hyb x hxy
      have legalB := legalLocal b (Or.inl rfl)
      have eqB := lowValueEq C b legalB
      intro a
      induction a using (cutWF 1).induction with
      | h a ja =>
        intro hab
        have legalA := legalLocal a (Or.inr hab)
        have eqA := lowValueEq C a legalA
        let l : W1 o := ⟨ParameterFreeReaders.Buchholz.Relative.map (lowValue C) (sourceWord a),legalA⟩
        let m : W1 o := ⟨ParameterFreeReaders.Buchholz.Relative.map (lowValue C) (sourceWord b),legalB⟩
        have labelLT : ParameterFreeReaders.Buchholz.Relative.Before (fun x y : Set.Iio o=>x.val<y.val) l.val m.val := by
          apply map_before_local _ (sourceWordBefore hab)
          intro x hx y hy hxy
          exact ih y (sourceSupportPred hy) x hxy
        have supportLT : ∀ x∈Support l.val, x.val<(wordTheta C m).val := by
          intro x hx
          change x∈Support (ParameterFreeReaders.Buchholz.Relative.map (lowValue C) (sourceWord a)) at hx
          rw [map_support] at hx
          obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
          have ta := sourceSupportPred ht
          change (lowValue C t).val<(wordTheta C ⟨_,legalB⟩).val
          rw [←eqB]
          exact ja t ta (trans ta hab)
        rw [eqA,eqB]
        exact wordThetaCompare C labelLT supportLT
  intro a b h
  exact step b a h
#print axioms lowValueStrict
end
end OrdinalAnalysis.HereditaryGoodstein
