import NativeHistoricalCodec
namespace NativeLongAsk.FinitePlan.Numeric
open Z3Source Z3Source.Diagram
open Aperture.Names Aperture.Names.Mixed Aperture.Names.Mixed.Numerics
open Aperture.Bridge Aperture.Code Aperture.Formula
noncomputable section
variable {B : Base}

/-- Raw ladder kinding on the public NativeLongAsk.Ty syntax. Its
constructors record only kind levels and the grade bound. This is
kept separate from the unavailable historical LongTy declaration. -/
inductive RawLongTy (grade : Nat) : (Nat → Nat) → Ty → Nat → Prop where
  | var {ctx i n} : ctx i = n → (kindSort n).level < grade → RawLongTy grade ctx (.var i) n
  | arr {ctx a b} : RawLongTy grade ctx a 0 → RawLongTy grade ctx b 0 → RawLongTy grade ctx (.arr a b) 0
  | all {ctx n b} : (kindSort n).level < grade → RawLongTy grade (setExtend n ctx) b 0 →
      RawLongTy grade ctx (.all (levelKind n) b) 0
  | lam {ctx n b} : (kindSort (n+1)).level < grade → RawLongTy grade (setExtend n ctx) b 0 →
      RawLongTy grade ctx (.lam (levelKind n) b) (n+1)
  | app {ctx n f a} : (kindSort (n+1)).level < grade → RawLongTy grade ctx f (n+1) →
      RawLongTy grade ctx a n → RawLongTy grade ctx (.app f a) 0

theorem annotateRawLongTy {grade ctx t n} (h : RawLongTy grade ctx t n) :
    ∃ T : HType, T.ty=t ∧ T.level=n ∧ HWellAt grade ctx T := by
  induction h with
  | var h h' => exact ⟨.var _ _,rfl,rfl,h,h'⟩
  | arr ha hb ia ib =>
    obtain ⟨A,eA,lA,hA⟩ := ia
    obtain ⟨D,eD,lD,hD⟩ := ib
    exact ⟨.arr A D,by simp [HType.ty,eA,eD],rfl,lA,lD,hA,hD⟩
  | all hn hb ih =>
    obtain ⟨T,eT,lT,hT⟩ := ih
    exact ⟨.all _ T,by simp [HType.ty,eT],rfl,hn,lT,hT⟩
  | lam hn hb ih =>
    obtain ⟨T,eT,lT,hT⟩ := ih
    exact ⟨.lam _ T,by simp [HType.ty,eT],rfl,hn,lT,hT⟩
  | app hn hf ha ihf iha =>
    obtain ⟨F,eF,lF,hF⟩ := ihf
    obtain ⟨A,eA,lA,hA⟩ := iha
    exact ⟨.app _ F A,by simp [HType.ty,eF,eA],rfl,hn,lF,lA,hF,hA⟩

theorem eraseRawLongTy {grade ctx T} (h : HWellAt grade ctx T) :
    RawLongTy grade ctx T.ty T.level := by
  induction T generalizing ctx with
  | var i n => exact .var h.1 h.2
  | arr a b ha hb =>
    exact .arr (h.1 ▸ ha h.2.2.1) (h.2.1 ▸ hb h.2.2.2)
  | all n b hb =>
    exact .all h.1 (h.2.1 ▸ hb h.2.2)
  | lam n b hb =>
    exact .lam h.1 (h.2.1 ▸ hb h.2.2)
  | app n f a hf ha =>
    exact .app h.1 (h.2.1 ▸ hf h.2.2.2.1) (h.2.2.1 ▸ ha h.2.2.2.2)

theorem levelKindInjective {n m : Nat} (h : levelKind n = levelKind m) : n=m := by
  induction n generalizing m with
  | zero => cases m <;> simp [levelKind] at h ⊢
  | succ n ih =>
    cases m with
    | zero => simp [levelKind] at h
    | succ m =>
      have h' := (Kind.arr.inj h).1
      exact congrArg Nat.succ (ih h')

theorem hTypeUniqueAnnotation (grade : Nat) (ctx : Nat → Nat) (A D : HType)
    (ha : HWellAt grade ctx A) (hd : HWellAt grade ctx D) (e : A.ty=D.ty) : A=D := by
  induction A generalizing ctx D with
  | var i n =>
    cases D <;> simp [HType.ty] at e
    rename_i j m
    subst j
    have en : n=m := ha.1.symm.trans hd.1
    subst m; rfl
  | arr a b ha' hb' =>
    cases D <;> simp [HType.ty] at e
    rename_i x y
    rw [ha' ctx x ha.2.2.1 hd.2.2.1 e.1,hb' ctx y ha.2.2.2 hd.2.2.2 e.2]
  | all n b hb =>
    cases D <;> simp [HType.ty] at e
    rename_i m x
    have en := levelKindInjective e.1
    subst m
    rw [hb _ x ha.2.2 hd.2.2 e.2]
  | lam n b hb =>
    cases D <;> simp [HType.ty] at e
    rename_i m x
    have en := levelKindInjective e.1
    subst m
    rw [hb _ x ha.2.2 hd.2.2 e.2]
  | app n f a hf ha' =>
    cases D <;> simp [HType.ty] at e
    rename_i m f' a'
    have eF := hf ctx f' ha.2.2.2.1 hd.2.2.2.1 e.1
    have eA := ha' ctx a' ha.2.2.2.2 hd.2.2.2.2 e.2
    have en : n=m := by
      have eq : f.level=n+1 := ha.2.1
      rw [eF,hd.2.1] at eq
      omega
    subst m
    rw [eF,eA]

/-- Lift every actual public raw one-step beta reduction of an admitted
long type. This is not a new conversion rule: the premise is the
original NativeLongAsk.TyStep. -/
theorem liftRawTyStep {a b : Ty} (hs : TyStep a b) :
    ∀ (ctx : Nat → Nat) (_hctx : ∀ i, Admitted B (ctx i)) (A : HType),
      A.ty=a → HWell B ctx A →
      ∃ D : HType, D.ty=b ∧ D.level=A.level ∧ HWell B ctx D ∧ HConv B.level ctx A D := by
  induction hs with
  | beta k b a =>
    intro ctx hc A eq ha
    cases A <;> simp [HType.ty] at eq
    rename_i n f x
    cases f <;> simp [HType.ty] at eq
    rename_i m body
    obtain ⟨⟨ek,eb⟩,ea⟩ := eq
    have ⟨hn,ef,ex,hf,hx⟩ := ha
    change m+1=n+1 at ef
    have em : m=n := by omega
    subst m
    have hp := hWellPlug ctx n x body hx ex hf.2.2 hc
    exact ⟨body.plug ctx x,by rw [HType.tyPlug,eb,ea],hp.1.trans hf.2.1,hp.2,.beta⟩
  | arrL hs ih =>
    intro ctx hc A eq ha
    cases A <;> simp [HType.ty] at eq
    rename_i x y
    obtain ⟨D,eD,lD,hD,cD⟩ := ih ctx hc x eq.1 ha.2.2.1
    exact ⟨.arr D y,by simp [HType.ty,eD,eq.2],rfl,⟨lD.trans ha.1,ha.2.1,hD,ha.2.2.2⟩,.arrL cD⟩
  | arrR hs ih =>
    intro ctx hc A eq ha
    cases A <;> simp [HType.ty] at eq
    rename_i x y
    obtain ⟨D,eD,lD,hD,cD⟩ := ih ctx hc y eq.2 ha.2.2.2
    exact ⟨.arr x D,by simp [HType.ty,eD,eq.1],rfl,⟨ha.1,lD.trans ha.2.1,ha.2.2.1,hD⟩,.arrR cD⟩
  | all hs ih =>
    intro ctx hc A eq ha
    cases A <;> simp [HType.ty] at eq
    rename_i n x
    obtain ⟨D,eD,lD,hD,cD⟩ := ih (setExtend n ctx) (admittedCtxExtend ctx hc n ha.1) x eq.2 ha.2.2
    exact ⟨.all n D,by simp [HType.ty,eD,eq.1],rfl,⟨ha.1,lD.trans ha.2.1,hD⟩,.all cD⟩
  | lam hs ih =>
    intro ctx hc A eq ha
    cases A <;> simp [HType.ty] at eq
    rename_i n x
    obtain ⟨D,eD,lD,hD,cD⟩ := ih (setExtend n ctx) (admittedCtxExtend ctx hc n (admittedPrev n ha.1)) x eq.2 ha.2.2
    exact ⟨.lam n D,by simp [HType.ty,eD,eq.1],rfl,⟨ha.1,lD.trans ha.2.1,hD⟩,.lam cD⟩
  | appL hs ih =>
    intro ctx hc A eq ha
    cases A <;> simp [HType.ty] at eq
    rename_i n f x
    obtain ⟨D,eD,lD,hD,cD⟩ := ih ctx hc f eq.1 ha.2.2.2.1
    exact ⟨.app n D x,by simp [HType.ty,eD,eq.2],rfl,⟨ha.1,lD.trans ha.2.1,ha.2.2.1,hD,ha.2.2.2.2⟩,.appL cD⟩
  | appR hs ih =>
    intro ctx hc A eq ha
    cases A <;> simp [HType.ty] at eq
    rename_i n f x
    obtain ⟨D,eD,lD,hD,cD⟩ := ih ctx hc x eq.2 ha.2.2.2.2
    exact ⟨.app n f D,by simp [HType.ty,eD,eq.1],rfl,⟨ha.1,ha.2.1,lD.trans ha.2.2.1,ha.2.2.2.1,hD⟩,.appR cD⟩

inductive RawTyFwd : Ty → Ty → Prop where
  | refl (a : Ty) : RawTyFwd a a
  | step {a b c} : TyStep a b → RawTyFwd b c → RawTyFwd a c

theorem liftRawTyFwd {a b : Ty} (hf : RawTyFwd a b) :
    ∀ (ctx : Nat → Nat) (_hctx : ∀ i, Admitted B (ctx i)) (A : HType),
      A.ty=a → HWell B ctx A →
      ∃ D : HType, D.ty=b ∧ D.level=A.level ∧ HWell B ctx D ∧ HConv B.level ctx A D := by
  induction hf with
  | refl t =>
    intro ctx hc A ha hw
    exact ⟨A,ha,rfl,hw,.refl⟩
  | step h hf ih =>
    intro ctx hc A ha hw
    obtain ⟨M,em,lm,hm,cm⟩ := liftRawTyStep h ctx hc A ha hw
    obtain ⟨D,ed,ld,hd,cd⟩ := ih ctx hc M em hm
    exact ⟨D,ed,ld.trans lm,hd,.trans hm cm cd⟩

#print axioms annotateRawLongTy
#print axioms hTypeUniqueAnnotation
#print axioms liftRawTyFwd
end
end NativeLongAsk.FinitePlan.Numeric
