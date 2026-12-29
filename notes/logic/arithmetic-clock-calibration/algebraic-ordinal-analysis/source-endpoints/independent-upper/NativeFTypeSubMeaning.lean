import NativeFTypeMeaning
namespace NativeLongAsk.FinitePlan.Numeric
open Z3Source Z3Source.Diagram
open Aperture.Names Aperture.Names.Mixed Aperture.Names.Mixed.Numerics
open Aperture.Bridge Aperture.Code Aperture.Formula
noncomputable section
variable {B : Base}

def FType.ren (r : Nat → Nat) : FType → FType
  | .var i => .var (r i)
  | .arr a b => .arr (a.ren r) (b.ren r)
  | .all b => .all (b.ren (upRen r))

def FType.upSub (s : Nat → FType) : Nat → FType
  | 0 => .var 0
  | i+1 => (s i).ren (·+1)

def FType.sub (s : Nat → FType) : FType → FType
  | .var i => s i
  | .arr a b => .arr (a.sub s) (b.sub s)
  | .all b => .all (b.sub (FType.upSub s))

def FType.plug (b a : FType) := b.sub (fun | 0 => a | i+1 => .var i)

theorem FType.tyRen (t : FType) (r : Nat → Nat) : (t.ren r).ty = t.ty.ren r := by
  induction t generalizing r with
  | var i => rfl
  | arr a b ha hb => simp only [FType.ren,FType.ty,Ty.ren,ha,hb]
  | all b hb => simp only [FType.ren,FType.ty,Ty.ren,hb]

theorem FType.tySub (t : FType) (s : Nat → FType) : (t.sub s).ty = t.ty.sub (fun i => (s i).ty) := by
  induction t generalizing s with
  | var i => rfl
  | arr a b ha hb => simp only [FType.sub,FType.ty,Ty.sub,ha,hb]
  | all b hb =>
    simp only [FType.sub,FType.ty,Ty.sub,hb]
    congr 2
    funext i
    cases i with
    | zero => rfl
    | succ i => exact FType.tyRen _ _

theorem FType.tyPlug (b a : FType) : (b.plug a).ty = b.ty.plug a.ty := by
  unfold FType.plug Ty.plug
  rw [FType.tySub]
  congr 1
  funext i
  cases i <;> rfl

theorem meaningCongr (t : FType) (η θ : Nat → Nat)
    (h : ∀ i v, setMem B (η i) v ↔ setMem B (θ i) v) (v : Q B) :
    Meaning B η t v ↔ Meaning B θ t v := by
  induction t generalizing η θ v with
  | var i => exact h i v
  | arr a b ha hb =>
    constructor
    · intro hm
      refine ⟨hm.1,?_⟩
      intro A D hA hD x hx hxm
      exact hm.2 A D (fun v => (hA v).trans (ha _ _ h v).symm)
        (fun v => (hD v).trans (hb _ _ h v).symm) x hx hxm
    · intro hm
      refine ⟨hm.1,?_⟩
      intro A D hA hD x hx hxm
      exact hm.2 A D (fun v => (hA v).trans (ha _ _ h v))
        (fun v => (hD v).trans (hb _ _ h v)) x hx hxm
  | all b hb =>
    constructor
    · intro hm
      refine ⟨hm.1,?_⟩
      intro a ha hc A D hA hD
      exact hm.2 a ha hc A D hA (fun v => (hD v).trans (hb _ _ (by
        intro i w; cases i with
        | zero => exact Iff.rfl
        | succ i => exact h i w) v).symm)
    · intro hm
      refine ⟨hm.1,?_⟩
      intro a ha hc A D hA hD
      exact hm.2 a ha hc A D hA (fun v => (hD v).trans (hb _ _ (by
        intro i w; cases i with
        | zero => exact Iff.rfl
        | succ i => exact h i w) v))

theorem meaningRen (t : FType) (η : Nat → Nat) (r : Nat → Nat) (v : Q B) :
    Meaning B η (t.ren r) v ↔ Meaning B (η ∘ r) t v := by
  induction t generalizing η r v with
  | var i => exact Iff.rfl
  | arr a b ha hb =>
    constructor
    · intro hm
      refine ⟨hm.1,?_⟩
      intro A D hA hD x hx hxm
      exact hm.2 A D (fun v => (hA v).trans (ha η r v).symm) (fun v => (hD v).trans (hb η r v).symm) x hx hxm
    · intro hm
      refine ⟨hm.1,?_⟩
      intro A D hA hD x hx hxm
      exact hm.2 A D (fun v => (hA v).trans (ha η r v)) (fun v => (hD v).trans (hb η r v)) x hx hxm
  | all b hb =>
    have eq (A : Nat) : (setExtend A η) ∘ upRen r = setExtend A (η ∘ r) := by
      funext i; cases i <;> rfl
    constructor
    · intro hm
      refine ⟨hm.1,?_⟩
      intro a ha hc A D hA hD
      exact hm.2 a ha hc A D hA (fun w => (hD w).trans (by rw [← eq]; exact (hb _ _ w).symm))
    · intro hm
      refine ⟨hm.1,?_⟩
      intro a ha hc A D hA hD
      exact hm.2 a ha hc A D hA (fun w => (hD w).trans (by rw [← eq]; exact hb _ _ w))

theorem meaningSub (t : FType) (η θ : Nat → Nat) (s : Nat → FType)
    (h : ∀ i, MeaningEq B η (s i) (θ i)) (v : Q B) :
    Meaning B η (t.sub s) v ↔ Meaning B θ t v := by
  induction t generalizing η θ s v with
  | var i => exact (h i v).symm
  | arr a b ha hb =>
    constructor
    · intro hm
      refine ⟨hm.1,?_⟩
      intro A D hA hD x hx hxm
      exact hm.2 A D (fun v => (hA v).trans (ha _ _ _ h v).symm) (fun v => (hD v).trans (hb _ _ _ h v).symm) x hx hxm
    · intro hm
      refine ⟨hm.1,?_⟩
      intro A D hA hD x hx hxm
      exact hm.2 A D (fun v => (hA v).trans (ha _ _ _ h v)) (fun v => (hD v).trans (hb _ _ _ h v)) x hx hxm
  | all b hb =>
    have ext (A : Nat) : ∀ i, MeaningEq B (setExtend A η) (FType.upSub s i) (setExtend A θ i) := by
      intro i w
      cases i with
      | zero => exact Iff.rfl
      | succ i =>
        change setMem B (θ i) w ↔ Meaning B (setExtend A η) ((s i).ren (·+1)) w
        exact (h i w).trans (meaningRen (s i) (setExtend A η) (·+1) w).symm
    constructor
    · intro hm
      refine ⟨hm.1,?_⟩
      intro a ha hc A D hA hD
      exact hm.2 a ha hc A D hA (fun w => (hD w).trans (hb _ _ _ (ext A) w).symm)
    · intro hm
      refine ⟨hm.1,?_⟩
      intro a ha hc A D hA hD
      exact hm.2 a ha hc A D hA (fun w => (hD w).trans (hb _ _ _ (ext A) w))

theorem meaningPlug (b a : FType) (η : Nat → Nat) (A : Nat) (hA : MeaningEq B η a A) (v : Q B) :
    Meaning B η (b.plug a) v ↔ Meaning B (setExtend A η) b v := by
  apply meaningSub
  intro i w
  cases i with
  | zero => exact hA w
  | succ i => exact Iff.rfl

theorem meaningArrIff (η : Nat → Nat) (a b : FType) (A D E : Nat)
    (hA : MeaningEq B η a A) (hD : MeaningEq B η b D) :
    MeaningEq B η (.arr a b) E ↔ ClosedArrEq (B:=B) A D E := by
  constructor
  · exact meaningArr η a b A D E hA hD
  · intro hE
    obtain ⟨F,hF⟩ := meaningExists (B:=B) η (.arr a b)
    have hf := meaningArr η a b A D F hA hD hF
    exact fun f => (hE f).trans ((hf f).symm.trans (hF f))

def meaningFamily (B : Base) (η : Nat → Nat) (b : FType) : PolyFamily B (.set .nat) where
  rel a A D := TyClosed a Aperture.PRA.Z ∧ ClosedCandidate (B:=B) A ∧ MeaningEq B (setExtend A η) b D
  witness rich ta c d := by
    apply Form.conj
    · exact witnessTyClosed rich ta (Aperture.Names.Mixed.Numerics.Term.fixed rich Aperture.PRA.Z)
    · apply Form.conj
      · exact witnessClosedCandidate rich c
      · apply allQ
        exact Form.iff (witnessMemberVar (Aperture.Names.Mixed.Numerics.Term.here B _) d.old)
          (witnessMeaning b (fun t n => (rich t n).old) (by
            intro i; cases i with
            | zero => exact c.old
            | succ i => exact (rich (.set .nat) (η i)).old)
            (Aperture.Names.Mixed.Numerics.Term.here B _))

theorem meaningAll (η : Nat → Nat) (b : FType) (E : Nat) :
    MeaningEq B η (.all b) E ↔ ClosedPolyEq (meaningFamily B η b) E := by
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

theorem meaningCN (η : Nat → Nat) (E : Nat) (hE : MeaningEq B η fCN E) : ChurchCandidate (B:=B) E := by
  have h := (meaningAll η _ E).mp hE
  intro f
  constructor
  · intro hf
    have h' := (h f).mp hf
    refine ⟨⟨h'.1.1,?_⟩,h'.2⟩
    rintro a ha A D ⟨hc,hA,F,hF,hD⟩
    have h₁ : MeaningEq B (setExtend A η) (.var 0) A := fun _ => Iff.rfl
    have h₂ := (meaningArrIff (setExtend A η) (.var 0) (.var 0) A A F h₁ h₁).mpr hF
    have h₃ := (meaningArrIff (setExtend A η) _ _ F F D h₂ h₂).mpr hD
    exact h'.1.2 a ha A D ⟨hc,hA,h₃⟩
  · intro hf
    refine (h f).mpr ⟨⟨hf.1.1,?_⟩,hf.2⟩
    rintro a ha A D ⟨hc,hA,hD⟩
    obtain ⟨F,hF⟩ := closedArrExists (B:=B) A A
    have h₁ : MeaningEq B (setExtend A η) (.var 0) A := fun _ => Iff.rfl
    have h₂ := (meaningArrIff (setExtend A η) (.var 0) (.var 0) A A F h₁ h₁).mpr hF
    have h₃ := meaningArr _ _ _ _ _ _ h₂ h₂ hD
    exact hf.1.2 a ha A D ⟨hc,hA,F,hF,h₃⟩

#print axioms meaningRen
#print axioms meaningSub
#print axioms meaningCN
end
end NativeLongAsk.FinitePlan.Numeric
