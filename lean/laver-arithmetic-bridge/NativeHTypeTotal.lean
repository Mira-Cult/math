import NativeHTypeMeaning
namespace NativeLongAsk.FinitePlan.Numeric
open Z3Source Z3Source.Diagram
open Aperture.Names Aperture.Names.Mixed Aperture.Names.Mixed.Numerics
open Aperture.Bridge Aperture.Code Aperture.Formula
noncomputable section
variable {B : Base}

def HEnv (B : Base) (ctx η : Nat → Nat) := ∀ i, kindValid B (ctx i) (η i)

theorem hEnvExtend (ctx η : Nat → Nat) (hη : HEnv B ctx η) (n A : Nat) (hA : kindValid B n A) :
    HEnv B (setExtend n ctx) (setExtend A η) := by
  intro i; cases i with
  | zero => exact hA
  | succ i => exact hη i

def hPolyFamily (B : Base) (ctx η : Nat → Nat) (n : Nat) (b : HType)
    (hn : Admitted B n) (eb : b.level=0) (hb : HWell B (setExtend n ctx) b) :
    PolyFamily B (kindSort n) where
  rel a A D := TyClosed a Aperture.PRA.Z ∧ kindValid B n A ∧ HMeaning B (setExtend A η) b D
  witness rich ta ca d := by
    exact Form.conj (witnessTyClosed rich ta (Aperture.Names.Mixed.Numerics.Term.fixed rich Aperture.PRA.Z))
      (Form.conj (witnessKindValid n hn rich ca)
        (witnessHMeaning (setExtend n ctx) b hb rich (by
          intro i; cases i with
          | zero => exact ca
          | succ i => exact rich (kindSort (ctx i)) (η i)) (levelAtom eb d)))

theorem hMeaningAll (ctx η : Nat → Nat) (n : Nat) (b : HType)
    (hn : Admitted B n) (eb : b.level=0) (hb : HWell B (setExtend n ctx) b) (E : Nat) :
    HMeaning B η (.all n b) E ↔ ClosedPolyEq (hPolyFamily B ctx η n b hn eb hb) E := by
  constructor
  · intro h f
    constructor
    · intro hh
      have he := (h f).mp hh
      refine ⟨⟨he.1.1,?_⟩,he.1.2⟩
      rintro a ha A D ⟨hc,hA,hD⟩
      exact he.2 a ha hc A D hA hD
    · intro hh
      exact (h f).mpr ⟨⟨hh.1.1,hh.2⟩,fun a ha hc A D hA hD => hh.1.2 a ha A D ⟨hc,hA,hD⟩⟩
  · intro h f
    constructor
    · intro hh
      have hh' := (h f).mp hh
      exact ⟨⟨hh'.1.1,hh'.2⟩,fun a ha hc A D hA hD => hh'.1.2 a ha A D ⟨hc,hA,hD⟩⟩
    · intro hh
      refine (h f).mpr ⟨⟨hh.1.1,?_⟩,hh.1.2⟩
      rintro a ha A D ⟨hc,hA,hD⟩
      exact hh.2 a ha hc A D hA hD

def hGraphFamily (B : Base) (ctx η : Nat → Nat) (n : Nat) (b : HType)
    (eb : b.level=0) (hb : HWell B (setExtend n ctx) b) :
    KindGraphFamily B n where
  rel A v := ∃ D : Nat, HMeaning B (setExtend A η) b D ∧ setMem B D v
  witness rich ca tv := by
    apply Form.some (s:=kindSort 0) (admittedZero B)
    exact Form.conj (witnessHMeaning (setExtend n ctx) b hb (fun t n => (rich t n).old) (by
        intro i; cases i with
        | zero => exact ca.old
        | succ i => exact (rich (kindSort (ctx i)) (η i)).old)
        (levelAtom eb (Atom.fresh (kindSort 0) _)))
      (witnessMemberVar tv.old (Atom.fresh (kindSort 0) _))

theorem hMeaningExists (ctx η : Nat → Nat) (t : HType) (ht : HWell B ctx t) (hη : HEnv B ctx η) :
    ∃ C, kindValid B t.level C ∧ HMeaning B η t C := by
  induction t generalizing ctx η with
  | var i n =>
    obtain ⟨he,ha⟩ := ht
    exact ⟨η i,he ▸ hη i,Same.refl ha _⟩
  | arr a b ha hb =>
    obtain ⟨ea,eb,hwa,hwb⟩ := ht
    obtain ⟨A,hA,eA⟩ := ha ctx η hwa hη
    obtain ⟨D,hD,eD⟩ := hb ctx η hwb hη
    obtain ⟨E,hE⟩ := closedArrExists (B:=B) A D
    exact ⟨E,closedArrClosed A D E hE,⟨A,D,eA,eD,hE⟩⟩
  | all n b hb =>
    obtain ⟨hn,eb,hw⟩ := ht
    let F := hPolyFamily B ctx η n b hn eb hw
    obtain ⟨E,hE⟩ := closedPolyExists F hn
    exact ⟨E,closedPolyClosed F E hE,(hMeaningAll ctx η n b hn eb hw E).mpr hE⟩
  | lam n b hb =>
    obtain ⟨hn,eb,hw⟩ := ht
    obtain ⟨F,hF,hE⟩ := kindGraphExists n hn (hGraphFamily B ctx η n b eb hw)
    exact ⟨F,hF,⟨hF,hE⟩⟩
  | app n f a hf ha =>
    obtain ⟨hn,ef,ea,hwf,hwa⟩ := ht
    obtain ⟨F,hF,eF⟩ := hf ctx η hwf hη
    obtain ⟨A,hA,eA⟩ := ha ctx η hwa hη
    obtain ⟨D,hD,eD⟩ := kindApplyExists n hn F A (ef ▸ hF)
    exact ⟨D,hD,⟨F,A,eF,eA,eD⟩⟩

theorem hMeaningValid (ctx η : Nat → Nat) (t : HType) (ht : HWell B ctx t) (hη : HEnv B ctx η)
    (C : Nat) (hC : HMeaning B η t C) : kindValid B t.level C := by
  induction t generalizing ctx η C with
  | var i n =>
    obtain ⟨he,ha⟩ := ht
    exact kindValidReplace n ha _ _ hC (he ▸ hη i)
  | arr a b ha hb =>
    obtain ⟨A,D,_,_,hE⟩ := hC
    exact closedArrClosed A D C hE
  | all n b hb =>
    exact fun f h => ((hC f).mp h).1
  | lam n b hb => exact hC.1
  | app n f a hf ha =>
    obtain ⟨hn,ef,ea,hwf,hwa⟩ := ht
    obtain ⟨F,A,eF,eA,eD⟩ := hC
    have hF := hf ctx η hwf hη F eF
    exact fun v hv => kindLookupValue n hn F A (ef ▸ hF) v ((eD v).mp hv)

theorem closedArrCongr (A D A' D' : Nat) (hA : Same B.table (kindSort 0) A A')
    (hD : Same B.table (kindSort 0) D D') (f : Q B) :
    ClosedArr A D f ↔ ClosedArr A' D' f := by
  have step (A D A' D' : Nat) (hA : Same B.table (kindSort 0) A A')
      (hD : Same B.table (kindSort 0) D D') : ClosedArr A D f → ClosedArr A' D' f := by
    intro h
    refine ⟨⟨h.1.1,?_⟩,h.2⟩
    intro v hv hm t ht hs
    exact compMonotone D D' (fun v => (starMemReplace D D' hD v).mp) t
      (h.1.2 v hv ((starMemReplace A A' hA v).mpr hm) t ht hs)
  exact ⟨step A D A' D' hA hD,
    step A' D' A D (Same.symm (admittedZero B) hA) (Same.symm (admittedZero B) hD)⟩

theorem hMeaningUnique (ctx η : Nat → Nat) (t : HType) (ht : HWell B ctx t) (hη : HEnv B ctx η)
    (C D : Nat) (hC : HMeaning B η t C) (hD : HMeaning B η t D) :
    Same B.table (kindSort t.level) C D := by
  induction t generalizing ctx η C D with
  | var i n =>
    obtain ⟨_,hn⟩ := ht
    exact Same.trans hn (Same.symm hn hC) hD
  | arr a b ha hb =>
    obtain ⟨ea,eb,hwa,hwb⟩ := ht
    obtain ⟨A,X,hA,hX,hC'⟩ := hC
    obtain ⟨A',X',hA',hX',hD'⟩ := hD
    have eA := ha ctx η hwa hη A A' hA hA'
    have eX := hb ctx η hwb hη X X' hX hX'
    exact starSameOfMem C D (fun v => (hC' v).trans ((closedArrCongr A X A' X' (ea ▸ eA) (eb ▸ eX) v).trans (hD' v).symm))
  | all n b hb =>
    exact starSameOfMem C D (fun v => (hC v).trans (hD v).symm)
  | lam n b hb =>
    exact kindSetExt n ht.1 C D hC.1 hD.1 (fun A hA v => (hC.2 A hA v).trans (hD.2 A hA v).symm)
  | app n f a hf ha =>
    obtain ⟨hn,ef,ea,hwf,hwa⟩ := ht
    obtain ⟨F,A,eF,eA,hC'⟩ := hC
    obtain ⟨F',A',eF',eA',hD'⟩ := hD
    have e₁ := hf ctx η hwf hη F F' eF eF'
    have e₂ := ha ctx η hwa hη A A' eA eA'
    exact starSameOfMem C D (fun v => (hC' v).trans
      ((kindLookupReplace n hn F F' A v (ef ▸ e₁)).trans ((kindLookupCongr n hn F' A A' v (ea ▸ e₂)).trans (hD' v).symm)))

theorem hMeaningReplace (ctx η : Nat → Nat) (t : HType) (ht : HWell B ctx t)
    (C D : Nat) (he : Same B.table (kindSort t.level) C D) (hC : HMeaning B η t C) :
    HMeaning B η t D :=
  Test.subst (hWellAdmitted ctx t ht)
    (witnessHMeaning ctx t ht (root.next _) (fun i => (Atom.fixed (kindSort (ctx i)) (η i)).old) (.fresh _ _))
    he hC

#print axioms hMeaningExists
#print axioms hMeaningValid
#print axioms hMeaningUnique
#print axioms hMeaningReplace
end
end NativeLongAsk.FinitePlan.Numeric
