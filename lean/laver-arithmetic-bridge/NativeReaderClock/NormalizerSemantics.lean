import NativeReaderClock.NormalizationIngress
import GradedClocks.Internal.ApertureTierFaithful
set_option autoImplicit false
set_option maxHeartbeats 350000
namespace NativeQuery.NativeReaderClock
open NativeLongAsk.FinitePlan.Numeric NativeQuery.NativeTypeWeakening
open NativeLongAsk (levelKind upRen)
open Aperture.Tier Aperture.Tier.Native
variable {A : Type} {B : Alg A}

def normMeaning (B : Alg A) (ctx : Nat→Nat) (t : RTy) (j : Nat) (D : Dict A) : Obj A j :=
  arg (sem B (normalizeType ctx t)) D j

theorem longMeaning (hb : Strict B) (j i : Nat) (D : Dict A) :
    arg (sem B (Alias.long j i)) D j=D j i := by
  induction j generalizing i D with
  | zero=>rfl
  | succ j ih=>
    funext x
    change B.ap j (push D j x (j+1) i) (arg (sem B (Alias.long j 0)) (push D j x) j)=D (j+1) i x
    rw [hb,ih,push0,pushN _ _ (by omega)]

theorem varMeaning (hb : Strict B) (ctx : Nat→Nat) (i : Nat) (j : Nat) (e : ctx i=j) (D : Dict A) :
    normMeaning B ctx (.var i) j D=D j (localIndex ctx i) := by
  unfold normMeaning normalizeType
  rw [e,longMeaning hb]

theorem semNConst (B : Alg A) (D E : Dict A) : sem B N D=sem B N E := by
  rfl

theorem arrMeaning (B : Alg A) (ctx : Nat→Nat) (a b : RTy) (D : Dict A) :
    normMeaning B ctx (.arr a b) 0 D=B.arrow (normMeaning B ctx a 0 D) (normMeaning B ctx b 0 D) := rfl

theorem allMeaning (B : Alg A) (ctx : Nat→Nat) (j : Nat) (b : RTy) (D : Dict A) :
    normMeaning B ctx (.all (levelKind j) b) 0 D=
      B.forallR j (fun x=>B.arrow (sem B N D) (normMeaning B (setExtend j ctx) b 0 (push D j x))) := by
  unfold normMeaning
  rw [normalizeAll]
  change B.forallR j (fun x=>B.arrow (sem B N (push D j x)) (sem B (normalizeType (setExtend j ctx) b) (push D j x))) = _
  rfl

theorem lamMeaning (B : Alg A) (ctx : Nat→Nat) (j : Nat) (b : RTy) (D : Dict A) :
    normMeaning B ctx (.lam (levelKind j) b) (j+1) D = fun x=>normMeaning B (setExtend j ctx) b 0 (push D j x) := by
  simp [normMeaning,normalizeType,kindLevelExact,arg]
  rfl

theorem appMeaning (hb : Strict B) {g j : Nat} {ctx : Nat→Nat} {f a : RTy}
    (ha : RawLongTy g ctx a j) (D : Dict A) :
    normMeaning B ctx (.app f a) 0 D=(normMeaning B ctx f (j+1) D) (normMeaning B ctx a j D) := by
  change sem B (normalizeType ctx (.app f a)) D = sem B (normalizeType ctx f) (push D j (arg (sem B (normalizeType ctx a)) D j))
  rw [normalizeApp ha,semInst hb]

theorem localIndexExtend (ctx : Nat→Nat) (j i : Nat) :
    localIndex (setExtend j ctx) (i+1)=localIndex ctx i+if j=ctx i then 1 else 0 := rfl

def EnvVia (ctx dst : Nat→Nat) (r : Nat→Nat) (D E : Dict A) : Prop :=
    ∀ i,E (ctx i) (localIndex dst (r i))=D (ctx i) (localIndex ctx i)

theorem viaLift {ctx dst : Nat→Nat} {r : Nat→Nat} {D E : Dict A}
    (hk : KindRen ctx dst r) (h : EnvVia ctx dst r D E) (j : Nat) (x : Obj A j) :
    EnvVia (setExtend j ctx) (setExtend j dst) (upRen r) (push D j x) (push E j x) := by
  intro i
  cases i with
  | zero=>simp [localIndex,setExtend,upRen]
  | succ i=>
    change push E j x (ctx i) (localIndex (setExtend j dst) (r i+1))=
      push D j x (ctx i) (localIndex (setExtend j ctx) (i+1))
    rw [localIndexExtend,localIndexExtend,hk i]
    by_cases e : j=ctx i
    · rw [ite_eq_left e,←e,pushS,pushS]
      exact e ▸ h i
    · rw [ite_eq_right e,pushN _ _ e,pushN _ _ e]
      simpa using h i

theorem viaShift (ctx : Nat→Nat) (D : Dict A) (j : Nat) (x : Obj A j) :
    EnvVia ctx (setExtend j ctx) Nat.succ D (push D j x) := by
  intro i
  rw [localIndexExtend]
  by_cases h : j=ctx i
  · rw [ite_eq_left h,←h,pushS]
  · rw [ite_eq_right h,pushN _ _ h,Nat.add_zero]

theorem normalizeRenSem (hb : Strict B) {g n : Nat} {ctx dst : Nat→Nat} {t : RTy}
    (h : RawLongTy g ctx t n) (r : Nat→Nat) (D E : Dict A)
    (hk : KindRen ctx dst r) (hv : EnvVia ctx dst r D E) :
    normMeaning B dst (t.ren r) n E=normMeaning B ctx t n D := by
  induction h generalizing dst r D E with
  | var e _=>
    rw [NativeLongAsk.Ty.ren,varMeaning hb _ _ _ ((hk _).trans e),varMeaning hb _ _ _ e]
    exact e ▸ hv _
  | arr _ _ ih₁ ih₂=>
    rw [NativeLongAsk.Ty.ren,arrMeaning,arrMeaning,ih₁ r D E hk hv,ih₂ r D E hk hv]
  | all _ _ ih=>
    rw [NativeLongAsk.Ty.ren,allMeaning,allMeaning,semNConst B E D]
    congr 1; funext x
    rw [ih (upRen r) _ _ (liftKindRen hk _) (viaLift hk hv _ x)]
  | lam _ _ ih=>
    rw [NativeLongAsk.Ty.ren,lamMeaning,lamMeaning]
    funext x
    exact ih (upRen r) _ _ (liftKindRen hk _) (viaLift hk hv _ x)
  | app _ hf ha ihf iha=>
    rw [NativeLongAsk.Ty.ren,appMeaning hb (kindRename ha _ _ hk),appMeaning hb ha,
      ihf r D E hk hv,iha r D E hk hv]

def EnvSub (B : Alg A) (ctx dst : Nat→Nat) (s : Nat→RTy) (D E : Dict A) : Prop :=
  ∀ i,normMeaning B dst (s i) (ctx i) E=D (ctx i) (localIndex ctx i)

theorem rawSubLift {g : Nat} {ctx dst : Nat→Nat} {s : Nat→RTy}
    (hs : ∀ i,RawLongTy g dst (s i) (ctx i)) (j : Nat) (hj : (kindSort j).level<g) :
    ∀ i,RawLongTy g (setExtend j dst) (NativeLongAsk.Ty.upSub s i) (setExtend j ctx i) := by
  intro i
  cases i with
  | zero=>exact .var rfl hj
  | succ i=>exact kindRename (hs i) _ _ (by intro i;rfl)

theorem subLiftEnv (hb : Strict B) {g : Nat} {ctx dst : Nat→Nat} {s : Nat→RTy} {D E : Dict A}
    (hs : ∀ i,RawLongTy g dst (s i) (ctx i)) (hv : EnvSub B ctx dst s D E) (j : Nat) (x : Obj A j) :
    EnvSub B (setExtend j ctx) (setExtend j dst) (NativeLongAsk.Ty.upSub s) (push D j x) (push E j x) := by
  intro i
  cases i with
  | zero=>
    change normMeaning B (setExtend j dst) (.var 0) j (push E j x)=push D j x j 0
    rw [varMeaning hb (setExtend j dst) 0 j rfl (push E j x)]
    simp [localIndex,push0]
  | succ i=>
    change normMeaning B (setExtend j dst) ((s i).ren Nat.succ) (ctx i) (push E j x)=
      push D j x (ctx i) (localIndex (setExtend j ctx) (i+1))
    rw [normalizeRenSem hb (hs i) Nat.succ E (push E j x) (by intro i;rfl) (viaShift dst E j x),hv i,localIndexExtend]
    by_cases e : j=ctx i
    · rw [ite_eq_left e,←e,pushS]
    · rw [ite_eq_right e,Nat.add_zero,pushN _ _ e]

theorem normalizeSubSem (hb : Strict B) {g n : Nat} {ctx dst : Nat→Nat} {t : RTy}
    (h : RawLongTy g ctx t n) (s : Nat→RTy) (D E : Dict A)
    (hs : ∀ i,RawLongTy g dst (s i) (ctx i)) (hv : EnvSub B ctx dst s D E) :
    normMeaning B dst (t.sub s) n E=normMeaning B ctx t n D := by
  induction h generalizing dst s D E with
  | var e _=>rw [NativeLongAsk.Ty.sub,varMeaning hb _ _ _ e];exact e ▸ hv _
  | arr _ _ ih₁ ih₂=>
    rw [NativeLongAsk.Ty.sub,arrMeaning,arrMeaning,ih₁ s D E hs hv,ih₂ s D E hs hv]
  | all hj _ ih=>
    rw [NativeLongAsk.Ty.sub,allMeaning,allMeaning,semNConst B E D]
    congr 1; funext x
    rw [ih _ _ _ (rawSubLift hs _ hj) (subLiftEnv hb hs hv _ x)]
  | @lam ctx j b hj hb' ih=>
    rw [NativeLongAsk.Ty.sub,lamMeaning,lamMeaning]
    funext x
    have hj' : (kindSort j).level<g := by rw [kindSortLevel] at hj ⊢;omega
    exact ih _ _ _ (rawSubLift hs _ hj') (subLiftEnv hb hs hv _ x)
  | app _ _ ha ihf iha=>
    rw [NativeLongAsk.Ty.sub,appMeaning hb (rawSub ha s hs),appMeaning hb ha,
      ihf s D E hs hv,iha s D E hs hv]

#print axioms normalizeRenSem
#print axioms normalizeSubSem
end NativeQuery.NativeReaderClock
