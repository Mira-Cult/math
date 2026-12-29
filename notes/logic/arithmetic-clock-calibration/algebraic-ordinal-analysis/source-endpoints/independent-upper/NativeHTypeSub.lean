import NativeHTypeTotal
namespace NativeLongAsk.FinitePlan.Numeric
open Z3Source Z3Source.Diagram
open Aperture.Names Aperture.Names.Mixed Aperture.Names.Mixed.Numerics
open Aperture.Bridge Aperture.Code Aperture.Formula
noncomputable section
variable {B : Base}

def HType.ren (r : Nat → Nat) : HType → HType
  | .var i n => .var (r i) n
  | .arr a b => .arr (a.ren r) (b.ren r)
  | .all n b => .all n (b.ren (upRen r))
  | .lam n b => .lam n (b.ren (upRen r))
  | .app n f a => .app n (f.ren r) (a.ren r)

def HType.upSub (s : Nat → HType) (n : Nat) : Nat → HType
  | 0 => .var 0 n
  | i+1 => (s i).ren (·+1)

def HType.sub (s : Nat → HType) : HType → HType
  | .var i _ => s i
  | .arr a b => .arr (a.sub s) (b.sub s)
  | .all n b => .all n (b.sub (HType.upSub s n))
  | .lam n b => .lam n (b.sub (HType.upSub s n))
  | .app n f a => .app n (f.sub s) (a.sub s)

def HType.plug (ctx : Nat → Nat) (b a : HType) := b.sub (fun | 0 => a | i+1 => .var i (ctx i))

theorem HType.renLevel (t : HType) (r : Nat → Nat) : (t.ren r).level = t.level := by cases t <;> rfl

theorem HType.tyRen (t : HType) (r : Nat → Nat) : (t.ren r).ty = t.ty.ren r := by
  induction t generalizing r <;> simp_all [HType.ren,HType.ty,Ty.ren]

theorem HType.tySub (t : HType) (s : Nat → HType) : (t.sub s).ty = t.ty.sub (fun i => (s i).ty) := by
  induction t generalizing s with
  | var i n => rfl
  | arr a b ha hb => simp only [HType.sub,HType.ty,Ty.sub,ha,hb]
  | all n b hb | lam n b hb =>
    simp only [HType.sub,HType.ty,Ty.sub,hb]
    congr 2
    funext i
    cases i with
    | zero => rfl
    | succ i => exact HType.tyRen _ _
  | app n a b ha hb => simp only [HType.sub,HType.ty,Ty.sub,ha,hb]

theorem HType.tyPlug (ctx : Nat → Nat) (b a : HType) : (b.plug ctx a).ty = b.ty.plug a.ty := by
  unfold HType.plug Ty.plug
  rw [HType.tySub]
  congr 1
  funext i
  cases i <;> rfl

theorem hWellRen (t : HType) (ctx ctx' : Nat → Nat) (r : Nat → Nat)
    (h : ∀ i, ctx' (r i) = ctx i) (ht : HWell B ctx t) : HWell B ctx' (t.ren r) := by
  induction t generalizing ctx ctx' r with
  | var i n =>
    exact ⟨(h i).trans ht.1,ht.2⟩
  | arr a b ha hb =>
    exact ⟨(a.renLevel r).trans ht.1,(b.renLevel r).trans ht.2.1,ha _ _ _ h ht.2.2.1,hb _ _ _ h ht.2.2.2⟩
  | all n b hb | lam n b hb =>
    refine ⟨ht.1,(b.renLevel _).trans ht.2.1,hb _ _ _ ?_ ht.2.2⟩
    intro i; cases i with
    | zero => rfl
    | succ i => exact h i
  | app n f a hf ha =>
    exact ⟨ht.1,(f.renLevel r).trans ht.2.1,(a.renLevel r).trans ht.2.2.1,hf _ _ _ h ht.2.2.2.1,ha _ _ _ h ht.2.2.2.2⟩

theorem hWellSub (t : HType) (ctx ctx' : Nat → Nat) (s : Nat → HType)
    (h : ∀ i, (s i).level=ctx i ∧ HWell B ctx' (s i)) (ht : HWell B ctx t) :
    (t.sub s).level=t.level ∧ HWell B ctx' (t.sub s) := by
  induction t generalizing ctx ctx' s with
  | var i n => exact ⟨(h i).1.trans ht.1,(h i).2⟩
  | arr a b ha hb =>
    obtain ⟨ea,ha'⟩ := ha _ _ _ h ht.2.2.1
    obtain ⟨eb,hb'⟩ := hb _ _ _ h ht.2.2.2
    exact ⟨rfl,ea.trans ht.1,eb.trans ht.2.1,ha',hb'⟩
  | all n b hb =>
    have h' : ∀ i, (HType.upSub s n i).level=setExtend n ctx i ∧ HWell B (setExtend n ctx') (HType.upSub s n i) := by
      intro i; cases i with
      | zero => exact ⟨rfl,rfl,ht.1⟩
      | succ i => exact ⟨((s i).renLevel _).trans (h i).1,hWellRen _ _ _ _ (fun _ => rfl) (h i).2⟩
    obtain ⟨eb,hb'⟩ := hb _ _ _ h' ht.2.2
    exact ⟨rfl,ht.1,eb.trans ht.2.1,hb'⟩
  | lam n b hb =>
    have h' : ∀ i, (HType.upSub s n i).level=setExtend n ctx i ∧ HWell B (setExtend n ctx') (HType.upSub s n i) := by
      intro i; cases i with
      | zero => exact ⟨rfl,rfl,admittedPrev n ht.1⟩
      | succ i => exact ⟨((s i).renLevel _).trans (h i).1,hWellRen _ _ _ _ (fun _ => rfl) (h i).2⟩
    obtain ⟨eb,hb'⟩ := hb _ _ _ h' ht.2.2
    exact ⟨rfl,ht.1,eb.trans ht.2.1,hb'⟩
  | app n f a hf ha =>
    obtain ⟨ef,hf'⟩ := hf _ _ _ h ht.2.2.2.1
    obtain ⟨ea,ha'⟩ := ha _ _ _ h ht.2.2.2.2
    exact ⟨rfl,ht.1,ef.trans ht.2.1,ea.trans ht.2.2.1,hf',ha'⟩

theorem hWellPlug (ctx : Nat → Nat) (n : Nat) (a b : HType) (ha : HWell B ctx a)
    (ea : a.level=n) (hb : HWell B (setExtend n ctx) b)
    (hc : ∀ i, Admitted B (ctx i)) :
    (b.plug ctx a).level=b.level ∧ HWell B ctx (b.plug ctx a) := by
  apply hWellSub _ _ _ _ _ hb
  intro i; cases i with
  | zero => exact ⟨ea,ha⟩
  | succ i => exact ⟨rfl,rfl,hc i⟩

theorem hMeaningRen (t : HType) (η : Nat → Nat) (r : Nat → Nat) (C : Nat) :
    HMeaning B η (t.ren r) C ↔ HMeaning B (η ∘ r) t C := by
  induction t generalizing η r C with
  | var i n => exact Iff.rfl
  | arr a b ha hb =>
    constructor
    · rintro ⟨A,D,hA,hD,h⟩; exact ⟨A,D,(ha _ _ _).mp hA,(hb _ _ _).mp hD,h⟩
    · rintro ⟨A,D,hA,hD,h⟩; exact ⟨A,D,(ha _ _ _).mpr hA,(hb _ _ _).mpr hD,h⟩
  | all n b hb =>
    have eq (A : Nat) : (setExtend A η) ∘ upRen r = setExtend A (η ∘ r) := by
      funext i; cases i <;> rfl
    constructor
    · intro h f
      constructor
      · intro hm
        have hh := (h f).mp hm
        exact ⟨hh.1,fun a ha hc A D hA hD => hh.2 a ha hc A D hA ((hb _ _ _).mpr (eq A ▸ hD))⟩
      · rintro ⟨hf,hf'⟩
        exact (h f).mpr ⟨hf,fun a ha hc A D hA hD => hf' a ha hc A D hA (eq A ▸ (hb _ _ _).mp hD)⟩
    · intro h f
      constructor
      · intro hm
        have hh := (h f).mp hm
        exact ⟨hh.1,fun a ha hc A D hA hD => hh.2 a ha hc A D hA (eq A ▸ (hb _ _ _).mp hD)⟩
      · rintro ⟨hf,hf'⟩
        exact (h f).mpr ⟨hf,fun a ha hc A D hA hD => hf' a ha hc A D hA ((hb _ _ _).mpr (eq A ▸ hD))⟩
  | lam n b hb =>
    have eq (A : Nat) : (setExtend A η) ∘ upRen r = setExtend A (η ∘ r) := by
      funext i; cases i <;> rfl
    constructor
    · rintro ⟨hv,h⟩
      refine ⟨hv,fun A hA v => (h A hA v).trans ?_⟩
      constructor
      · rintro ⟨hc,D,hD,hm⟩; exact ⟨hc,D,eq A ▸ (hb _ _ _).mp hD,hm⟩
      · rintro ⟨hc,D,hD,hm⟩; exact ⟨hc,D,(hb _ _ _).mpr (eq A ▸ hD),hm⟩
    · rintro ⟨hv,h⟩
      refine ⟨hv,fun A hA v => (h A hA v).trans ?_⟩
      constructor
      · rintro ⟨hc,D,hD,hm⟩; exact ⟨hc,D,(hb _ _ _).mpr (eq A ▸ hD),hm⟩
      · rintro ⟨hc,D,hD,hm⟩; exact ⟨hc,D,eq A ▸ (hb _ _ _).mp hD,hm⟩
  | app n f a hf ha =>
    constructor
    · rintro ⟨F,A,eF,eA,h⟩; exact ⟨F,A,(hf _ _ _).mp eF,(ha _ _ _).mp eA,h⟩
    · rintro ⟨F,A,eF,eA,h⟩; exact ⟨F,A,(hf _ _ _).mpr eF,(ha _ _ _).mpr eA,h⟩

theorem hMeaningSub (t : HType) (ctx η θ : Nat → Nat) (s : Nat → HType)
    (ht : HWell B ctx t)
    (h : ∀ i C, HMeaning B η (s i) C ↔ Same B.table (kindSort (ctx i)) (θ i) C) (C : Nat) :
    HMeaning B η (t.sub s) C ↔ HMeaning B θ t C := by
  induction t generalizing ctx η θ s C with
  | var i n =>
    have he := ht.1
    exact (h i C).trans (by rw [he]; rfl)
  | arr a b ha hb =>
    constructor
    · rintro ⟨A,D,hA,hD,h'⟩; exact ⟨A,D,(ha _ _ _ _ ht.2.2.1 h _).mp hA,(hb _ _ _ _ ht.2.2.2 h _).mp hD,h'⟩
    · rintro ⟨A,D,hA,hD,h'⟩; exact ⟨A,D,(ha _ _ _ _ ht.2.2.1 h _).mpr hA,(hb _ _ _ _ ht.2.2.2 h _).mpr hD,h'⟩
  | all n b hb =>
    have ext (A : Nat) : ∀ i D, HMeaning B (setExtend A η) (HType.upSub s n i) D ↔
        Same B.table (kindSort (setExtend n ctx i)) (setExtend A θ i) D := by
      intro i D; cases i with
      | zero => exact Iff.rfl
      | succ i => exact (hMeaningRen _ (setExtend A η) (·+1) D).trans (h i D)
    constructor
    · intro hm f
      constructor
      · intro hf
        have hh := (hm f).mp hf
        exact ⟨hh.1,fun a ha hc A D hA hD => hh.2 a ha hc A D hA ((hb _ _ _ _ ht.2.2 (ext A) _).mpr hD)⟩
      · rintro ⟨hv,hv'⟩
        exact (hm f).mpr ⟨hv,fun a ha hc A D hA hD => hv' a ha hc A D hA ((hb _ _ _ _ ht.2.2 (ext A) _).mp hD)⟩
    · intro hm f
      constructor
      · intro hf
        have hh := (hm f).mp hf
        exact ⟨hh.1,fun a ha hc A D hA hD => hh.2 a ha hc A D hA ((hb _ _ _ _ ht.2.2 (ext A) _).mp hD)⟩
      · rintro ⟨hv,hv'⟩
        exact (hm f).mpr ⟨hv,fun a ha hc A D hA hD => hv' a ha hc A D hA ((hb _ _ _ _ ht.2.2 (ext A) _).mpr hD)⟩
  | lam n b hb =>
    have ext (A : Nat) : ∀ i D, HMeaning B (setExtend A η) (HType.upSub s n i) D ↔
        Same B.table (kindSort (setExtend n ctx i)) (setExtend A θ i) D := by
      intro i D; cases i with
      | zero => exact Iff.rfl
      | succ i => exact (hMeaningRen _ (setExtend A η) (·+1) D).trans (h i D)
    constructor
    · rintro ⟨hv,h'⟩
      refine ⟨hv,fun A hA v => (h' A hA v).trans ?_⟩
      constructor
      · rintro ⟨hc,D,hD,hm⟩; exact ⟨hc,D,(hb _ _ _ _ ht.2.2 (ext A) _).mp hD,hm⟩
      · rintro ⟨hc,D,hD,hm⟩; exact ⟨hc,D,(hb _ _ _ _ ht.2.2 (ext A) _).mpr hD,hm⟩
    · rintro ⟨hv,h'⟩
      refine ⟨hv,fun A hA v => (h' A hA v).trans ?_⟩
      constructor
      · rintro ⟨hc,D,hD,hm⟩; exact ⟨hc,D,(hb _ _ _ _ ht.2.2 (ext A) _).mpr hD,hm⟩
      · rintro ⟨hc,D,hD,hm⟩; exact ⟨hc,D,(hb _ _ _ _ ht.2.2 (ext A) _).mp hD,hm⟩
  | app n f a hf ha =>
    constructor
    · rintro ⟨F,A,eF,eA,h'⟩; exact ⟨F,A,(hf _ _ _ _ ht.2.2.2.1 h _).mp eF,(ha _ _ _ _ ht.2.2.2.2 h _).mp eA,h'⟩
    · rintro ⟨F,A,eF,eA,h'⟩; exact ⟨F,A,(hf _ _ _ _ ht.2.2.2.1 h _).mpr eF,(ha _ _ _ _ ht.2.2.2.2 h _).mpr eA,h'⟩

theorem hMeaningPlug (ctx η : Nat → Nat) (n : Nat) (b a : HType)
    (hb : HWell B (setExtend n ctx) b) (ha : HWell B ctx a) (ea : a.level=n)
    (hη : HEnv B ctx η) (A : Nat) (hA : HMeaning B η a A) (C : Nat) :
    HMeaning B η (b.plug ctx a) C ↔ HMeaning B (setExtend A η) b C := by
  apply hMeaningSub _ _ _ _ _ hb
  intro i D; cases i with
  | zero =>
    constructor
    · intro hD; exact ea ▸ hMeaningUnique ctx η a ha hη A D hA hD
    · intro hm; exact hMeaningReplace ctx η a ha A D (ea.symm ▸ hm) hA
  | succ i => exact Iff.rfl

#print axioms hWellSub
#print axioms hMeaningSub
#print axioms hMeaningPlug
end
end NativeLongAsk.FinitePlan.Numeric
