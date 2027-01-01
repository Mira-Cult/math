import OrderGradedTyping
import NativeRawForwardBridge
set_option autoImplicit false
set_option warningAsError true
namespace NativeLongAsk
open OrderPotential OrderGradedTyping
open FinitePlan.Numeric Z3Source

theorem gradeZeroKind {k : Kind} (h : AllowedKind 0 k) : k=.star := by
  obtain ⟨n,hn,rfl⟩:=h
  have e:n=0:=by omega
  rw [e]; rfl

theorem gradeZeroNoTyStep {Δ : List Kind} {a b : Ty} {k : Kind}
    (h : Graded 0 Δ a k) (e : TyStep a b) : False := by
  induction h generalizing b with
  | var => cases e
  | arr h1 h2 ih1 ih2 => cases e with
    | arrL e=>exact ih1 e
    | arrR e=>exact ih2 e
  | all _ h ih => cases e with
    | all e=>exact ih e
  | lam h _ _ => cases gradeZeroKind h
  | app f _ _ _ => cases gradeZeroKind f.allowed

theorem gradeZeroConvert {Δ : List Kind} {a b : Ty} {k : Kind}
    (h : Conversion 0 Δ k a b) : a=b := by
  induction h with
  | refl=>rfl
  | edge e ha _=>exact False.elim (gradeZeroNoTyStep ha e)
  | symm _ ih=>exact ih.symm
  | trans _ _ ih1 ih2=>exact ih1.trans ih2

theorem zeroExtend : setExtend 0 (fun _=>0)=(fun _=>0) := by
  funext n; cases n <;> rfl

theorem gradeZeroRawTy {Δ : List Kind} {t : Ty} {k : Kind}
    (h : Graded 0 Δ t k) : RawLongTy 2 (fun _=>0) t 0 := by
  induction h with
  | var _ _ => exact .var rfl (by decide)
  | arr _ _ ih1 ih2 => exact .arr ih1 ih2
  | all hk _ ih =>
    cases gradeZeroKind hk
    refine .all (n:=0) (by decide) ?_
    rw [zeroExtend]
    exact ih
  | lam hk _ _ => cases gradeZeroKind hk
  | app hf _ _ _ => cases gradeZeroKind hf.allowed

theorem gradeZeroRaw {Δ : List Kind} {Γ : List Ty} {t : Term} {a : Ty}
    (h : GTyped 0 Δ Γ t a) : RawTypedFwd 2 (fun _=>0) Γ t a := by
  induction h with
  | var h _ => exact .var h
  | lam ha _ ih => exact .lam (gradeZeroRawTy ha) ih
  | app _ _ ihf ihx=>exact .app ihf ihx
  | gen hk _ ih =>
    cases gradeZeroKind hk
    refine .gen (n:=0) (by decide) ?_
    rw [zeroExtend]
    exact ih
  | spec hf ha ih =>
    cases gradeZeroKind ha.allowed
    exact .spec (n:=0) ih (gradeZeroRawTy ha)
  | ask _ ih => exact .ask ih
  | conv _ he ih => rw [←gradeZeroConvert he]; exact ih

theorem gradedScoped {g : Nat} {Δ : List Kind} {t : Ty} {k : Kind} (h : Graded g Δ t k) :
    tyScoped Δ.length t := by
  induction h with
  | var h _ => exact List.getElem?_eq_some_iff.mp h |>.1
  | arr _ _ ih1 ih2 => exact ⟨ih1,ih2⟩
  | all _ _ ih=>exact ih
  | lam _ _ ih=>exact ih
  | app _ _ ih1 ih2=>exact ⟨ih1,ih2⟩

theorem gtypedScoped {g : Nat} {Δ : List Kind} {Γ : List Ty} {t : Term} {a : Ty}
    (h : GTyped g Δ Γ t a) : tmScoped Γ.length Δ.length t := by
  induction h with
  | var h _ => exact List.getElem?_eq_some_iff.mp h |>.1
  | lam ha _ ih=>exact ⟨gradedScoped ha,ih⟩
  | app _ _ ih1 ih2=>exact ⟨ih1,ih2⟩
  | gen _ _ ih=>simpa only [tmScoped,List.length_map,List.length_cons] using ih
  | spec _ ha ih=>exact ⟨ih,gradedScoped ha⟩
  | ask _ ih=>exact ih
  | conv _ _ ih=>exact ih

#print axioms gradeZeroRaw
#print axioms gtypedScoped
end NativeLongAsk
