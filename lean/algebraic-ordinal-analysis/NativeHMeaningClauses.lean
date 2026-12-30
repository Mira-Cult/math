import NativeHTypeConversion
namespace NativeLongAsk.FinitePlan.Numeric
open Z3Source Z3Source.Diagram
open Aperture.Names Aperture.Names.Mixed Aperture.Names.Mixed.Numerics
open Aperture.Bridge Aperture.Code Aperture.Formula
noncomputable section
variable {B : Base}

theorem hMeaningArr (ctx η : Nat → Nat) (a b : HType) (ha : HWell B ctx a) (hb : HWell B ctx b)
    (ea : a.level=0) (eb : b.level=0) (hη : HEnv B ctx η)
    (A D E : Nat) (hA : HMeaning B η a A) (hD : HMeaning B η b D) :
    HMeaning B η (.arr a b) E ↔ ClosedArrEq (B:=B) A D E := by
  constructor
  · rintro ⟨A',D',hA',hD',hE⟩ f
    have eA := hMeaningUnique ctx η a ha hη A' A hA' hA
    have eD := hMeaningUnique ctx η b hb hη D' D hD' hD
    exact (hE f).trans (closedArrCongr A' D' A D (ea ▸ eA) (eb ▸ eD) f)
  · intro h
    exact ⟨A,D,hA,hD,h⟩

def hCN : HType := .all 0 (.arr (.arr (.var 0 0) (.var 0 0)) (.arr (.var 0 0) (.var 0 0)))

theorem hCNWell (ctx : Nat → Nat) : HWell B ctx hCN := by
  refine ⟨admittedZero B,rfl,rfl,rfl,?_,?_⟩
  all_goals exact ⟨rfl,rfl,⟨rfl,admittedZero B⟩,⟨rfl,admittedZero B⟩⟩

theorem hCNMeaning (ctx η : Nat → Nat) (hη : HEnv B ctx η) (E : Nat)
    (hE : HMeaning B η hCN E) : ChurchCandidate (B:=B) E := by
  have hb : HWell B (setExtend 0 ctx) (.arr (.var 0 0) (.var 0 0)) :=
    ⟨rfl,rfl,⟨rfl,admittedZero B⟩,⟨rfl,admittedZero B⟩⟩
  have he (A F : Nat) (hA : ClosedCandidate (B:=B) A) :
      HMeaning B (setExtend A η) (.arr (.var 0 0) (.var 0 0)) F ↔ ClosedArrEq (B:=B) A A F :=
    hMeaningArr _ _ _ _ hb.2.2.1 hb.2.2.2 rfl rfl (hEnvExtend ctx η hη 0 A hA)
      A A F (Same.refl (admittedZero B) _) (Same.refl (admittedZero B) _)
  intro f
  constructor
  · intro hf
    have h := (hE f).mp hf
    refine ⟨⟨h.1.1,?_⟩,h.1.2⟩
    rintro a ha A D ⟨hc,hA,F,hF,hD⟩
    exact h.2 a ha hc A D hA ⟨F,F,(he A F hA).mpr hF,(he A F hA).mpr hF,hD⟩
  · intro hf
    refine (hE f).mpr ⟨⟨hf.1.1,hf.2⟩,?_⟩
    rintro a ha hc A D hA ⟨F,F',hF,hF',hD⟩
    have hEq := hMeaningUnique (setExtend 0 ctx) (setExtend A η) _ hb (hEnvExtend ctx η hη 0 A hA) F' F hF' hF
    have hEq' : ClosedArrEq (B:=B) F F D := fun v =>
      (hD v).trans (closedArrCongr F F' F F (Same.refl (admittedZero B) _) hEq v)
    exact hf.1.2 a ha A D ⟨hc,hA,F,(he A F hA).mp hF,hEq'⟩

#print axioms hMeaningArr
#print axioms hCNMeaning
end
end NativeLongAsk.FinitePlan.Numeric
