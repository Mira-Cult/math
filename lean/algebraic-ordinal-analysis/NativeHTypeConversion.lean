import NativeHTypeSub
namespace NativeLongAsk.FinitePlan.Numeric
open Z3Source Z3Source.Diagram
open Aperture.Names Aperture.Names.Mixed Aperture.Names.Mixed.Numerics
open Aperture.Bridge Aperture.Code Aperture.Formula
noncomputable section
variable {B : Base}

theorem hGraphLookupMeaning (ctx η : Nat → Nat) (n : Nat) (b : HType)
    (_hn : Admitted B (n+1)) (eb : b.level=0) (hb : HWell B (setExtend n ctx) b)
    (hη : HEnv B ctx η) (F A D : Nat) (hF : HMeaning B η (.lam n b) F)
    (hA : kindValid B n A) (hD : HMeaning B (setExtend A η) b D) (v : Q B) :
    kindLookup n F A v ↔ setMem B D v := by
  have hη' := hEnvExtend ctx η hη n A hA
  constructor
  · intro hh
    obtain ⟨_,D',hD',hv⟩ := (hF.2 A hA v).mp hh
    have he := hMeaningUnique (setExtend n ctx) (setExtend A η) b hb hη' D' D hD' hD
    exact (starMemReplace D' D (eb ▸ he) v).mp hv
  · intro hv
    have hc := hMeaningValid (setExtend n ctx) (setExtend A η) b hb hη' D hD
    have cv : kindValid B 0 D := eb ▸ hc
    exact (hF.2 A hA v).mpr ⟨cv v hv,D,hD,hv⟩

theorem hMeaningBeta (ctx η : Nat → Nat) (n : Nat) (b a : HType)
    (_hc : ∀ i, Admitted B (ctx i)) (hη : HEnv B ctx η)
    (ht : HWell B ctx (.app n (.lam n b) a)) (D : Nat) :
    HMeaning B η (.app n (.lam n b) a) D ↔ HMeaning B η (b.plug ctx a) D := by
  obtain ⟨hn,_,ea,⟨_,eb,hb⟩,ha⟩ := ht
  constructor
  · rintro ⟨F,A,hF,hA,hD⟩
    have hAv := hMeaningValid ctx η a ha hη A hA
    have hAv' := ea ▸ hAv
    obtain ⟨D',_,hD'⟩ := hMeaningExists (setExtend n ctx) (setExtend A η) b hb (hEnvExtend ctx η hη n A hAv')
    have he := starSameOfMem D' D (fun v => (hGraphLookupMeaning ctx η n b hn eb hb hη F A D' hF hAv' hD' v).symm.trans (hD v).symm)
    have hD'' := hMeaningReplace _ _ _ hb D' D (eb.symm ▸ he) hD'
    exact (hMeaningPlug ctx η n b a hb ha ea hη A hA D).mpr hD''
  · intro hD
    obtain ⟨F,_,hF⟩ := hMeaningExists ctx η (.lam n b) ⟨hn,eb,hb⟩ hη
    obtain ⟨A,hAv,hA⟩ := hMeaningExists ctx η a ha hη
    have hD' := (hMeaningPlug ctx η n b a hb ha ea hη A hA D).mp hD
    exact ⟨F,A,hF,hA,fun v => (hGraphLookupMeaning ctx η n b hn eb hb hη F A D hF (ea ▸ hAv) hD' v).symm⟩

/-- Congruence and conversion for the finite-kind ladder, with the
ordinary type-beta rule. All intermediate types respect the grade. -/
inductive HConv (grade : Nat) : (Nat → Nat) → HType → HType → Prop where
  | refl {ctx a} : HConv grade ctx a a
  | beta {ctx n b a} : HConv grade ctx (.app n (.lam n b) a) (b.plug ctx a)
  | arrL {ctx a a' b} : HConv grade ctx a a' → HConv grade ctx (.arr a b) (.arr a' b)
  | arrR {ctx a b b'} : HConv grade ctx b b' → HConv grade ctx (.arr a b) (.arr a b')
  | all {ctx n b b'} : HConv grade (setExtend n ctx) b b' → HConv grade ctx (.all n b) (.all n b')
  | lam {ctx n b b'} : HConv grade (setExtend n ctx) b b' → HConv grade ctx (.lam n b) (.lam n b')
  | appL {ctx n f f' a} : HConv grade ctx f f' → HConv grade ctx (.app n f a) (.app n f' a)
  | appR {ctx n f a a'} : HConv grade ctx a a' → HConv grade ctx (.app n f a) (.app n f a')
  | symm {ctx a b} : HConv grade ctx a b → HConv grade ctx b a
  | trans {ctx a b c} : HWellAt grade ctx b → HConv grade ctx a b → HConv grade ctx b c → HConv grade ctx a c

theorem admittedCtxExtend (ctx : Nat → Nat) (h : ∀ i, Admitted B (ctx i)) (n : Nat) (hn : Admitted B n) :
    ∀ i, Admitted B (setExtend n ctx i) := by
  intro i; cases i with
  | zero => exact hn
  | succ i => exact h i

theorem hConversionSound {ctx a b} (h : HConv B.level ctx a b) :
    HWell B ctx a → HWell B ctx b → (∀ i, Admitted B (ctx i)) →
    ∀ η : Nat → Nat, HEnv B ctx η → ∀ C, HMeaning B η a C ↔ HMeaning B η b C := by
  induction h with
  | refl => exact fun _ _ _ _ _ _ => Iff.rfl
  | beta =>
    intro ha hb hc η hη D
    exact hMeaningBeta _ _ _ _ _ hc hη ha D
  | arrL h ih =>
    intro ha hb hc η hη E
    have e := ih ha.2.2.1 hb.2.2.1 hc η hη
    constructor
    · rintro ⟨A,D,hA,hD,hE⟩; exact ⟨A,D,(e A).mp hA,hD,hE⟩
    · rintro ⟨A,D,hA,hD,hE⟩; exact ⟨A,D,(e A).mpr hA,hD,hE⟩
  | arrR h ih =>
    intro ha hb hc η hη E
    have e := ih ha.2.2.2 hb.2.2.2 hc η hη
    constructor
    · rintro ⟨A,D,hA,hD,hE⟩; exact ⟨A,D,hA,(e D).mp hD,hE⟩
    · rintro ⟨A,D,hA,hD,hE⟩; exact ⟨A,D,hA,(e D).mpr hD,hE⟩
  | all h ih =>
    rename_i ctx n b b'
    intro ha hb hc η hη E
    have e (A : Nat) (hA : kindValid B n A) := ih ha.2.2 hb.2.2 (admittedCtxExtend ctx hc n ha.1)
      (setExtend A η) (hEnvExtend ctx η hη n A hA)
    constructor
    · intro hm f
      constructor
      · intro hf
        have hh := (hm f).mp hf
        exact ⟨hh.1,fun a ha hca A D hA hD => hh.2 a ha hca A D hA ((e A hA D).mpr hD)⟩
      · rintro ⟨hv,hv'⟩
        exact (hm f).mpr ⟨hv,fun a ha hca A D hA hD => hv' a ha hca A D hA ((e A hA D).mp hD)⟩
    · intro hm f
      constructor
      · intro hf
        have hh := (hm f).mp hf
        exact ⟨hh.1,fun a ha hca A D hA hD => hh.2 a ha hca A D hA ((e A hA D).mp hD)⟩
      · rintro ⟨hv,hv'⟩
        exact (hm f).mpr ⟨hv,fun a ha hca A D hA hD => hv' a ha hca A D hA ((e A hA D).mpr hD)⟩
  | lam h ih =>
    rename_i ctx n b b'
    intro ha hb hc η hη F
    have e (A : Nat) (hA : kindValid B n A) := ih ha.2.2 hb.2.2
      (admittedCtxExtend ctx hc n (admittedPrev n ha.1)) (setExtend A η) (hEnvExtend ctx η hη n A hA)
    constructor
    · rintro ⟨hv,h'⟩
      refine ⟨hv,fun A hA v => (h' A hA v).trans ?_⟩
      constructor
      · rintro ⟨hc,D,hD,hm⟩; exact ⟨hc,D,(e A hA D).mp hD,hm⟩
      · rintro ⟨hc,D,hD,hm⟩; exact ⟨hc,D,(e A hA D).mpr hD,hm⟩
    · rintro ⟨hv,h'⟩
      refine ⟨hv,fun A hA v => (h' A hA v).trans ?_⟩
      constructor
      · rintro ⟨hc,D,hD,hm⟩; exact ⟨hc,D,(e A hA D).mpr hD,hm⟩
      · rintro ⟨hc,D,hD,hm⟩; exact ⟨hc,D,(e A hA D).mp hD,hm⟩
  | appL h ih =>
    intro ha hb hc η hη D
    have e := ih ha.2.2.2.1 hb.2.2.2.1 hc η hη
    constructor
    · rintro ⟨F,A,hF,hA,hD⟩; exact ⟨F,A,(e F).mp hF,hA,hD⟩
    · rintro ⟨F,A,hF,hA,hD⟩; exact ⟨F,A,(e F).mpr hF,hA,hD⟩
  | appR h ih =>
    intro ha hb hc η hη D
    have e := ih ha.2.2.2.2 hb.2.2.2.2 hc η hη
    constructor
    · rintro ⟨F,A,hF,hA,hD⟩; exact ⟨F,A,hF,(e A).mp hA,hD⟩
    · rintro ⟨F,A,hF,hA,hD⟩; exact ⟨F,A,hF,(e A).mpr hA,hD⟩
  | symm h ih =>
    intro ha hb hc η hη C
    exact (ih hb ha hc η hη C).symm
  | trans hm h1 h2 ih1 ih2 =>
    intro ha hb hc η hη C
    exact (ih1 ha hm hc η hη C).trans (ih2 hm hb hc η hη C)

#print axioms hMeaningBeta
#print axioms hConversionSound
end
end NativeLongAsk.FinitePlan.Numeric
