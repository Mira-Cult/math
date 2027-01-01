import NativeReaderClock.NormalizerSemantics
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace NativeQuery.NativeReaderClock
open NativeLongAsk.FinitePlan.Numeric NativeQuery.NativeTypeWeakening
open NativeLongAsk (levelKind upRen TyStep)
open Aperture.Tier Aperture.Tier.Native
variable {A : Type} {B : Alg A}

def weakDict (D : Dict A) (j : Nat) : Dict A := fun k i=>D k (bump j k i)

theorem weakVia (ctx : Nat→Nat) (D : Dict A) (j : Nat) :
    EnvVia ctx (setExtend j ctx) Nat.succ (weakDict D j) D := by
  intro i
  rw [localIndexExtend]
  by_cases h : j=ctx i
  · simp [h,weakDict,bump]
  · simp [h,weakDict,bump]

theorem normalizeWeakSem (hb : Strict B) {g : Nat} {ctx : Nat→Nat} {a : RTy}
    (ha : RawLongTy g ctx a 0) (j : Nat) (E : Dict A) :
    sem B (normalizeType (setExtend j ctx) (a.ren Nat.succ)) E =
      sem B (rename (bump j) (normalizeType ctx a)) E := by
  have h := normalizeRenSem hb ha Nat.succ (weakDict E j) E (by intro i;rfl) (weakVia ctx E j)
  exact h.trans (viaSem B (r:=bump j) (Γ:=weakDict E j) (Δ:=E) (fun k i=>rfl) (normalizeType ctx a)).symm

def plugSub (a : RTy) : Nat→RTy := fun | 0=>a | i+1=>.var i

theorem plugMeaning (hb : Strict B) {g j : Nat} {ctx : Nat→Nat} {b a : RTy}
    (hc : ∀ i,(kindSort (ctx i)).level<g)
    (hbody : RawLongTy g (setExtend j ctx) b 0) (ha : RawLongTy g ctx a j) (E : Dict A) :
    normMeaning B ctx (b.plug a) 0 E=
      normMeaning B (setExtend j ctx) b 0 (push E j (normMeaning B ctx a j E)) := by
  let s:=plugSub a
  let X:=normMeaning B ctx a j E
  let D:=push E j X
  have hs : ∀ i,RawLongTy g ctx (s i) (setExtend j ctx i) := by
    intro i;cases i with
    | zero=>exact ha
    | succ i=>exact .var rfl (hc i)
  have hv : EnvSub B (setExtend j ctx) ctx s D E := by
    intro i
    cases i with
    | zero=>change X=push E j X j 0;rw [push0]
    | succ i=>
      change normMeaning B ctx (.var i) (ctx i) E=push E j X (ctx i) (localIndex (setExtend j ctx) (i+1))
      rw [varMeaning hb _ _ _ rfl,localIndexExtend]
      by_cases h : j=ctx i
      · rw [ite_eq_left h,←h,pushS]
      · rw [ite_eq_right h,Nat.add_zero,pushN _ _ h]
  exact normalizeSubSem hb hbody s D E hs hv

theorem normalizePlugSem (hb : Strict B) {g j : Nat} {ctx : Nat→Nat} {b a : RTy}
    (hc : ∀ i,(kindSort (ctx i)).level<g)
    (hbody : RawLongTy g (setExtend j ctx) b 0) (ha : RawLongTy g ctx a j) (E : Dict A) :
    sem B (normalizeType ctx (b.plug a)) E=
      sem B (inst j 0 (normalizeType ctx a) (normalizeType (setExtend j ctx) b)) E := by
  rw [semInst hb]
  exact plugMeaning hb hc hbody ha E

theorem normalizeStepSem (hb : Strict B) {g n : Nat} {ctx : Nat→Nat} {t u : RTy}
    (hc : ∀ i,(kindSort (ctx i)).level<g) (ht : RawLongTy g ctx t n)
    (e : TyStep t u) (D : Dict A) : normMeaning B ctx t n D=normMeaning B ctx u n D := by
  induction e generalizing ctx n D with
  | beta k b a=>
    cases ht with
    | app hj hf ha=>
      cases hf with
      | lam hj' hbody=>
        rw [appMeaning hb ha,lamMeaning]
        exact (plugMeaning hb hc hbody ha D).symm
  | arrL e ih=>
    cases ht with
    | arr ha hb'=>rw [arrMeaning,arrMeaning,ih hc ha D]
  | arrR e ih=>
    cases ht with
    | arr ha hb'=>rw [arrMeaning,arrMeaning,ih hc hb' D]
  | all e ih=>
    cases ht with
    | all hj hbody=>
      rw [allMeaning,allMeaning]
      congr 1;funext x
      rw [ih (extendedKindBound hc hj) hbody (push D _ x)]
  | lam e ih=>
    cases ht with
    | lam hj hbody=>
      rename_i j
      have hj' : (kindSort j).level<g := by rw [kindSortLevel] at hj ⊢;omega
      rw [lamMeaning,lamMeaning]
      funext x
      exact ih (extendedKindBound hc hj') hbody (push D _ x)
  | appL e ih=>
    cases ht with
    | app _ hf ha=>rw [appMeaning hb ha,appMeaning hb ha,ih hc hf D]
  | appR e ih=>
    cases ht with
    | app _ hf ha=>rw [appMeaning hb ha,appMeaning hb (rawKindStep hc ha e),ih hc ha D]

theorem normalizeFwdSem (hb : Strict B) {g n : Nat} {ctx : Nat→Nat} {t u : RTy}
    (hc : ∀ i,(kindSort (ctx i)).level<g) (ht : RawLongTy g ctx t n)
    (e : RawTyFwd t u) (D : Dict A) : normMeaning B ctx t n D=normMeaning B ctx u n D := by
  induction e with
  | refl=>rfl
  | step e _ ih=>exact (normalizeStepSem hb hc ht e D).trans (ih (rawKindStep hc ht e))

/-- The faithful syntax interpretation separates the actual normalized
annotations, so semantic substitution/weakening equality is literal
syntax equality of the original addressed hereditary operations. -/
theorem normalizationLaws (g : Nat) : NormalizationLaws g where
  weakening _ctx j _a ha := Faithful.semInjective (fun D=>normalizeWeakSem Faithful.modelStrict ha j D)
  substitution _ctx _j _b _a hc hbody ha := Faithful.semInjective (fun D=>normalizePlugSem Faithful.modelStrict hc hbody ha D)
  conversion _ctx _a _b hc ha e := Faithful.semInjective (fun D=>normalizeFwdSem Faithful.modelStrict hc ha e D)

/-- Actual raw native typing to the finite normalized annotation
certificate, with no normalization laws supplied as hypotheses. -/
theorem compileEveryRawTyped {g : Nat} {t : NativeLongAsk.Term} {a : RTy}
    (h : RawTypedFwd (g+2) (fun _=>0) [] t a) :
    Nonempty (NormalizedCheck g [] (NativeQuery.NativeAnnotationErasure.shape t) (normalizeType (fun _=>0) a)) :=
  normalizeRawRoot (normalizationLaws g) h

#print axioms normalizationLaws
#print axioms compileEveryRawTyped
end NativeQuery.NativeReaderClock
