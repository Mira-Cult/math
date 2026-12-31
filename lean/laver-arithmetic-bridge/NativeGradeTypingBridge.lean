import OrderGradedTyping
import NativeRawForwardBridge

/-! Transport of explicitly graded operator typing into the original
finite-order-arithmetic semantic candidate calculus. Symmetric legal
type conversion uses the already verified HConv.symm rule. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
namespace NativeQuery.GradeTypingBridge
open NativeLongAsk NativeLongAsk.OrderPotential NativeLongAsk.OrderGradedTyping
open NativeLongAsk.FinitePlan.Numeric
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed Aperture.Names.Mixed.Numerics
noncomputable section

def level : Kind → Nat
  | .star => 0
  | .arr a _ => level a+1

theorem levelLevelKind (n : Nat) : level (levelKind n)=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [level,levelKind,ih]

theorem allowedLevel {g : Nat} {k : Kind} (h : AllowedKind g k) : level k≤g ∧ levelKind (level k)=k := by
  obtain ⟨n,h,nEq⟩ := h
  subst k
  rw [levelLevelKind]
  exact ⟨h,rfl⟩

def rawCtx (Δ : List Kind) (i : Nat) : Nat := (Δ[i]?.map level).getD 0

theorem rawCtxCons (Δ : List Kind) (k : Kind) : rawCtx (k::Δ)=setExtend (level k) (rawCtx Δ) := by
  funext i; cases i <;> rfl

theorem kindBound {g : Nat} {k : Kind} (h : AllowedKind g k) : (kindSort (level k)).level<g+2 := by
  rw [kindSortLevel]
  have := (allowedLevel h).1
  omega

theorem kindArrow {g : Nat} {k l : Kind} (h : AllowedKind g (.arr k l)) : l=.star := by
  obtain ⟨n,hn,e⟩ := h
  cases n with
  | zero => simp [levelKind] at e
  | succ n => exact (Kind.arr.inj (show levelKind (n+1)=.arr k l from e.symm)).2.symm

theorem gradedRaw {g : Nat} {Δ : List Kind} {t : Ty} {k : Kind} (h : Graded g Δ t k) :
    RawLongTy (g+2) (rawCtx Δ) t (level k) := by
  induction h with
  | var e a => exact .var (by simp [rawCtx,e]) (kindBound a)
  | arr _ _ ia ib => exact .arr ia ib
  | @all Δ k b a _ ih =>
    have hk := (allowedLevel a).2
    rw [rawCtxCons] at ih
    have hh := RawLongTy.all (kindBound a) ih
    simpa only [hk,level] using hh
  | @lam Δ k b l a _ ih =>
    have he := kindArrow a
    subst l
    have hk := (allowedLevel (allowedChildren a).1).2
    have hb : (kindSort (level k+1)).level<g+2 := kindBound a
    rw [rawCtxCons] at ih
    have h := RawLongTy.lam hb ih
    simpa only [hk,level] using h
  | @app Δ f a k l hf ha iff ia =>
    have allowed := hf.allowed
    have e := kindArrow allowed
    subst l
    exact .app (kindBound allowed) iff ia

theorem admittedCtx {g : Nat} {Δ : List Kind} (h : ContextOK g Δ) (M : Henkin (g+2)) :
    ∀ i, Admitted (⟨g+2,by omega,M⟩ : Base) (rawCtx Δ i) := by
  intro i
  cases e : Δ[i]? with
  | none => simp [rawCtx,e,Admitted,kindSortLevel]
  | some k => simpa [rawCtx,e,Admitted] using kindBound (h i k e)

theorem gradedScoped {g : Nat} {Δ : List Kind} {t : Ty} {k : Kind} (h : Graded g Δ t k) :
    tyScoped Δ.length t := by
  induction h with
  | var e _ => exact (List.getElem?_eq_some_iff.mp e).choose
  | arr _ _ ia ib => exact ⟨ia,ib⟩
  | all _ _ ih => exact ih
  | lam _ _ ih => exact ih
  | app _ _ iff ia => exact ⟨iff,ia⟩

theorem typedScoped {g : Nat} {Δ : List Kind} {Γ : List Ty} {t : Term} {a : Ty}
    (h : GTyped g Δ Γ t a) : tmScoped Γ.length Δ.length t := by
  induction h with
  | var e _ => exact (List.getElem?_eq_some_iff.mp e).choose
  | lam ha _ ih => exact ⟨gradedScoped ha,ih⟩
  | app _ _ iff ia => exact ⟨iff,ia⟩
  | gen _ _ ih => simpa only [List.length_map,List.length_cons,tmScoped] using ih
  | spec _ ha ih => exact ⟨ih,gradedScoped ha⟩
  | ask _ ih => exact ih
  | conv _ _ ih => exact ih

abbrev modelBase {g : Nat} (M : Henkin (g+2)) : Base := ⟨g+2,by omega,M⟩

theorem liftConversion {g : Nat} (M : Henkin (g+2)) {Δ : List Kind} {k : Kind} {a b : Ty}
    (h : Conversion g Δ k a b) (hΔ : ContextOK g Δ) {A D : HType}
    (ha : A.ty=a) (hd : D.ty=b) (hwa : HWell (modelBase M) (rawCtx Δ) A)
    (hwd : HWell (modelBase M) (rawCtx Δ) D) : HConv (g+2) (rawCtx Δ) A D := by
  let B := modelBase M
  have hc := admittedCtx hΔ M
  induction h generalizing A D with
  | refl h =>
    have e := hTypeUniqueAnnotation (g+2) (rawCtx Δ) A D hwa hwd (ha.trans hd.symm)
    subst D; exact .refl
  | edge e hA hD =>
    obtain ⟨D',eD,_,hwD',c⟩ := liftRawTyStep (B:=B) e (rawCtx Δ) hc A ha hwa
    have eq := hTypeUniqueAnnotation (g+2) (rawCtx Δ) D' D hwD' hwd (eD.trans hd.symm)
    exact eq ▸ c
  | symm h ih => exact .symm (ih hd ha hwd hwa)
  | trans h j ih ij =>
    obtain ⟨E,eE,_,hE⟩ := annotateRawLongTy (gradedRaw h.endpoints.2)
    exact .trans hE (ih ha eE hwa hE) (ij eE hd hE hwd)

/-- The exact existing HType annotations for a fully grade-explicit pure
or reader term. The host typing derivation determines a finite target
annotation. Intermediate conversions use actual HConv symmetry. -/
theorem annotateGraded {g : Nat} (M : Henkin (g+2)) {Δ : List Kind} {Γ : List Ty} {t : Term} {a : Ty}
    (ht : GTyped g Δ Γ t a) (hΔ : ContextOK g Δ) :
    ∀ (Γ' : List HType), Γ'.map HType.ty=Γ → HContext (g+2) (rawCtx Δ) Γ' →
      ∃ A : HType, A.ty=a ∧ HTyped (g+2) (rawCtx Δ) Γ' t A := by
  let B := modelBase M
  induction ht with
  | var h hA =>
    rename_i Δ Γ i a
    intro Γ' hΓ hw
    rw [←hΓ,List.getElem?_map] at h
    cases e : Γ'[i]? with
    | none => simp [e] at h
    | some A =>
      simp [e] at h
      have hm := List.mem_of_getElem? e
      exact ⟨A,h,.var e (hw A hm).1 (hw A hm).2⟩
  | lam hA ht ih =>
    rename_i Δ Γ a b m
    intro Γ' hΓ hw
    obtain ⟨A,eA,lA,hA'⟩ := annotateRawLongTy (gradedRaw hA)
    have hΓ' : (A::Γ').map HType.ty=a::Γ := by simp [eA,hΓ]
    have hw' : HContext (g+2) (rawCtx Δ) (A::Γ') := by
      intro Y hy
      rcases List.mem_cons.mp hy with eq|hh
      · subst Y; exact ⟨lA,hA'⟩
      · exact hw _ hh
    obtain ⟨D,eD,hD⟩ := ih hΔ (A::Γ') hΓ' hw'
    refine ⟨.arr A D,by simp [HType.ty,eA,eD],?_⟩
    rw [←eA]
    exact .lam lA hA' hD
  | app hf hx ihf ihx =>
    rename_i Δ Γ f x a b
    intro Γ' hΓ hw
    obtain ⟨F,eF,hF⟩ := ihf hΔ Γ' hΓ hw
    obtain ⟨A,eA,hA⟩ := ihx hΔ Γ' hΓ hw
    cases F <;> simp [HType.ty] at eF
    rename_i L R
    have hc := admittedCtx hΔ M
    have hwa := hTypedWell (B:=B) hA hc
    have hwf := (hTypedWell (B:=B) hF hc).2
    have eLA := hTypeUniqueAnnotation (g+2) (rawCtx Δ) L A hwf.2.2.1 hwa.2 (eF.1.trans eA.symm)
    subst L
    exact ⟨R,eF.2,.app hF hA⟩
  | gen hk ht ih =>
    rename_i Δ Γ k b m
    intro Γ' hΓ hw
    obtain ⟨j,hj,rfl⟩ := hk
    have hΓ' := annotatedContextErase Γ'
    rw [hΓ] at hΓ'
    have hc := admittedCtx hΔ M
    have Hctx := annotatedContextLift (B:=B) (rawCtx Δ) j Γ' hw
    have ctxEq := rawCtxCons Δ (levelKind j)
    rw [levelLevelKind] at ctxEq
    obtain ⟨A,eA,hA⟩ := ih (hΔ.cons ⟨j,hj,rfl⟩) (Γ'.map (fun a=>a.ren (·+1))) hΓ'
      (ctxEq.symm ▸ Hctx)
    rw [ctxEq] at hA
    exact ⟨.all j A,by simp [HType.ty,eA],.gen (by rw [kindSortLevel];omega) hA⟩
  | spec hf ha ih =>
    rename_i Δ Γ f k b a
    intro Γ' hΓ hw
    obtain ⟨j,hj,rfl⟩ := ha.allowed
    obtain ⟨F,eF,hF⟩ := ih hΔ Γ' hΓ hw
    have hraw := gradedRaw ha
    rw [levelLevelKind] at hraw
    obtain ⟨A,eA,lA,hA'⟩ := annotateRawLongTy hraw
    cases F <;> simp [HType.ty] at eF
    rename_i m D
    have en := levelKindInjective eF.1
    subst m
    refine ⟨D.plug (rawCtx Δ) A,by rw [HType.tyPlug,eA,eF.2],?_⟩
    rw [←eA]
    exact .spec hF lA hA'
  | ask hf ih =>
    rename_i Δ Γ f a
    intro Γ' hΓ hw
    obtain ⟨F,eF,hF⟩ := ih hΔ Γ' hΓ hw
    cases F <;> simp [HType.ty] at eF
    rename_i L R
    have hc := admittedCtx hΔ M
    have hwf := (hTypedWell (B:=B) hF hc).2
    have eLC := hTypeUniqueAnnotation (g+2) (rawCtx Δ) L hCN hwf.2.2.1 (hCNWell (B:=B) _) (eF.1.trans hCNTy.symm)
    subst L
    exact ⟨R,eF.2,.ask hF⟩
  | conv ht hcv ih =>
    rename_i Δ Γ m a b
    intro Γ' hΓ hw
    obtain ⟨A,eA,hA⟩ := ih hΔ Γ' hΓ hw
    have hwa := hTypedWell (B:=B) hA (admittedCtx hΔ M)
    obtain ⟨D,eD,lD,hD⟩ := annotateRawLongTy (gradedRaw hcv.endpoints.2)
    exact ⟨D,eD,.conv hA (liftConversion M hcv hΔ eA eD hwa.2 hD) lD hD⟩

theorem rootAnnotation {g : Nat} (M : Henkin (g+2)) {t : Term} {a : Ty}
    (h : GTyped g [] [] t a) : ∃ A, A.ty=a ∧ HTyped (g+2) (fun _=>0) [] t A := by
  exact annotateGraded M h (by intro i k hi; simp at hi) [] rfl (by intro A h; simp at h)

#print axioms liftConversion
#print axioms annotateGraded
#print axioms rootAnnotation
#print axioms gradedRaw
#print axioms typedScoped
end
end NativeQuery.GradeTypingBridge
