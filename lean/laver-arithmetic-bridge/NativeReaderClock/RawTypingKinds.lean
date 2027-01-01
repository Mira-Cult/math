import NativeTypeWeakening
set_option autoImplicit false
namespace NativeQuery.NativeReaderClock
open NativeLongAsk (Term Ty TyStep CN levelKind)
open NativeLongAsk.FinitePlan.Numeric
open NativeQuery.NativeTypeWeakening

theorem rawKindBound {g j : Nat} {ctx : Nat→Nat} {a : Ty} (hk : 2≤g)
    (h : RawLongTy g ctx a j) : (kindSort j).level<g := by
  cases h <;> first | assumption | (rw [kindSortLevel]; omega)

theorem rawSub {g : Nat} {ctx dst : Nat→Nat} {t : Ty} {k : Nat}
    (h : RawLongTy g ctx t k) (s : Nat→Ty)
    (hs : ∀ i,RawLongTy g dst (s i) (ctx i)) : RawLongTy g dst (t.sub s) k := by
  induction h generalizing dst s with
  | var e _=>exact e ▸ hs _
  | arr _ _ ih₁ ih₂=>exact .arr (ih₁ s hs) (ih₂ s hs)
  | all hk _ ih=>
    apply RawLongTy.all hk
    apply ih
    intro i
    cases i with
    | zero=>exact .var rfl hk
    | succ i=>exact kindRename (hs i) _ _ (by intro i;rfl)
  | lam hk _ ih=>
    apply RawLongTy.lam hk
    apply ih
    intro i
    cases i with
    | zero=>
      apply RawLongTy.var rfl
      simp only [setExtend]
      rw [kindSortLevel] at hk ⊢
      omega
    | succ i=>exact kindRename (hs i) _ _ (by intro i;rfl)
  | app hk _ _ ihf iha=>exact .app hk (ihf s hs) (iha s hs)

theorem rawPlug {g n k : Nat} {ctx : Nat→Nat} {b a : Ty}
    (hc : ∀ i,(kindSort (ctx i)).level<g)
    (hb : RawLongTy g (setExtend n ctx) b k) (ha : RawLongTy g ctx a n) :
    RawLongTy g ctx (b.plug a) k := by
  apply rawSub hb
  intro i
  cases i with
  | zero=>exact ha
  | succ i=>exact .var rfl (hc i)

theorem extendedKindBound {g : Nat} {ctx : Nat→Nat} {n : Nat}
    (hc : ∀ i,(kindSort (ctx i)).level<g) (hn : (kindSort n).level<g) :
    ∀ i,(kindSort (setExtend n ctx i)).level<g := by
  intro i;cases i with
  | zero=>exact hn
  | succ i=>exact hc i

theorem rawKindStep {g : Nat} {ctx : Nat→Nat} {t u : Ty} {k : Nat}
    (hc : ∀ i,(kindSort (ctx i)).level<g) (h : RawLongTy g ctx t k)
    (e : TyStep t u) : RawLongTy g ctx u k := by
  induction e generalizing ctx k with
  | beta l b a=>
    cases h with
    | app hk hf ha=>
      cases hf with
      | lam hk' hb=>exact rawPlug hc hb ha
  | arrL e ih=>cases h with | arr ha hb=>exact .arr (ih hc ha) hb
  | arrR e ih=>cases h with | arr ha hb=>exact .arr ha (ih hc hb)
  | all e ih=>cases h with | all hn hb=>exact .all hn (ih (extendedKindBound hc hn) hb)
  | lam e ih=>
    cases h with
    | lam hn hb=>
      rename_i n
      have hn' : (kindSort n).level<g := by
        rw [kindSortLevel] at hn ⊢; omega
      exact .lam hn (ih (extendedKindBound hc hn') hb)
  | appL e ih=>cases h with | app hn hf ha=>exact .app hn (ih hc hf) ha
  | appR e ih=>cases h with | app hn hf ha=>exact .app hn hf (ih hc ha)

theorem rawKindFwd {g k : Nat} {ctx : Nat→Nat} {a b : Ty}
    (hc : ∀ i,(kindSort (ctx i)).level<g) (ha : RawLongTy g ctx a k)
    (h : RawTyFwd a b) : RawLongTy g ctx b k := by
  induction h with
  | refl=>exact ha
  | step e _ ih=>exact ih (rawKindStep hc ha e)

def RawCtxWell (g : Nat) (ctx : Nat→Nat) (Γ : List Ty) : Prop :=
  ∀ (i : Nat) (a : Ty),Γ[i]?=some a→RawLongTy g ctx a 0

theorem rawCtxCons {g : Nat} {ctx : Nat→Nat} {Γ : List Ty} {a : Ty}
    (h : RawCtxWell g ctx Γ) (ha : RawLongTy g ctx a 0) : RawCtxWell g ctx (a::Γ) := by
  intro i b e
  cases i with
  | zero=>change some a=some b at e;cases e;exact ha
  | succ i=>exact h _ _ e

theorem rawCtxWeak {g : Nat} {ctx : Nat→Nat} {Γ : List Ty}
    (h : RawCtxWell g ctx Γ) (n : Nat) : RawCtxWell g (setExtend n ctx) (Γ.map (fun a=>a.ren (·+1))) := by
  intro i b e
  rw [List.getElem?_map] at e
  cases ha : Γ[i]? with
  | none=>simp [ha] at e
  | some a=>
    simp [ha] at e
    subst b
    exact kindRename (h _ _ ha) _ _ (by intro i;rfl)

theorem rawAllInv {g n : Nat} {ctx : Nat→Nat} {b : Ty}
    (h : RawLongTy g ctx (.all (levelKind n) b) 0) :
    (kindSort n).level<g ∧ RawLongTy g (setExtend n ctx) b 0 := by
  generalize e : Ty.all (levelKind n) b=x at h
  cases h <;> simp_all
  case all m a hm ha =>
    obtain ⟨ek,eb⟩:=e
    have em := levelKindInjective ek
    subst m; subst a
    exact ⟨hm,ha⟩

theorem rawTypedResult {g : Nat} {ctx : Nat→Nat} {Γ : List Ty} {t : Term} {a : Ty}
    (h : RawTypedFwd (g+2) ctx Γ t a) (hc : ∀ i,(kindSort (ctx i)).level<g+2)
    (hΓ : RawCtxWell (g+2) ctx Γ) : RawLongTy (g+2) ctx a 0 := by
  induction h with
  | var e=>exact hΓ _ _ e
  | lam ha _ ih=>exact .arr ha (ih hc (rawCtxCons hΓ ha))
  | app _ _ ihf _=>cases ihf hc hΓ with | arr _ hb=>exact hb
  | gen hn _ ih=>exact .all hn (ih (extendedKindBound hc hn) (rawCtxWeak hΓ _))
  | spec _ ha ih=>exact rawPlug hc (rawAllInv (ih hc hΓ)).2 ha
  | ask _ ih=>cases ih hc hΓ with | arr _ hb=>exact hb
  | conv _ e ih=>exact rawKindFwd hc (ih hc hΓ) e

#print axioms rawKindFwd
#print axioms rawTypedResult
end NativeQuery.NativeReaderClock
