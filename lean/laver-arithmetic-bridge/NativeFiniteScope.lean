import AddressedTypeTranslation

/-! A finite kind context with a forbidden default rules out unbound
type indices structurally. The type derivations themselves certify
closedness; no new decision procedure or assumed scope premise. -/
namespace NativeQuery.NativeReaderClosedness
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000
open NativeLongAsk.FinitePlan.Numeric
open NativeLongAsk (Term Ty CN)
open NativeQuery.AddressedTypeTranslation

theorem kindScoped {g : Nat} {κ : List Nat} {a : Ty} {j : Nat}
    (h : RawLongTy (g+2) (context g κ) a j) : tyScoped κ.length a := by
  generalize he : context g κ = ctx at h
  induction h generalizing κ with
  | var e hk =>
    rename_i ctx i j
    change i < κ.length
    apply Classical.byContradiction
    intro hn
    have e' : κ[i]? = none := List.getElem?_eq_none (by omega)
    rw [←he,context,e'] at e
    change g+2 = j at e
    rw [←e,kindSortLevel] at hk
    omega
  | arr a b ia ib => exact ⟨ia he,ib he⟩
  | all hk b ih =>
    rename_i ctx n b
    exact ih (κ:=n::κ) (by rw [contextCons,he])
  | lam hk b ih =>
    rename_i ctx n b
    exact ih (κ:=n::κ) (by rw [contextCons,he])
  | app hk f a ihf iha => exact ⟨ihf he,iha he⟩

theorem termScoped {g : Nat} {κ : List Nat} {Γ : List Ty} {t : Term} {a : Ty}
    (h : RawTypedFwd (g+2) (context g κ) Γ t a) :
    tmScoped Γ.length κ.length t := by
  generalize he : context g κ = ctx at h
  induction h generalizing κ with
  | var e => exact List.getElem?_eq_some_iff.mp e |>.choose
  | lam hA hT ih =>
    exact ⟨kindScoped (he.symm ▸ hA),ih he⟩
  | app f x ihf ihx => exact ⟨ihf he,ihx he⟩
  | gen hk hT ih =>
    rename_i ctx Γ n b m
    have h := ih (κ:=n::κ) (by rw [contextCons,he])
    simpa [tmScoped] using h
  | spec f x ih => exact ⟨ih he,kindScoped (he.symm ▸ x)⟩
  | ask f ih => exact ih he
  | conv t e ih => exact ih he

def ContextAgreement (k : Nat) (ctx dst : Nat → Nat) :=
  ∀ i, (kindSort (ctx i)).level < k → ctx i = dst i

theorem extendAgreement {k : Nat} {ctx dst : Nat → Nat}
    (h : ContextAgreement k ctx dst) (j : Nat) :
    ContextAgreement k (setExtend j ctx) (setExtend j dst) := by
  intro i hi; cases i with
  | zero => rfl
  | succ i => exact h i hi

theorem kindRebase {k : Nat} {ctx : Nat → Nat} {a : Ty} {n : Nat}
    (h : RawLongTy k ctx a n) (dst : Nat → Nat) (e : ContextAgreement k ctx dst) :
    RawLongTy k dst a n := by
  induction h generalizing dst with
  | var h hk => exact .var ((e _ (h ▸ hk)).symm.trans h) hk
  | arr a b ia ib => exact .arr (ia _ e) (ib _ e)
  | all h b ih => exact .all h (ih _ (extendAgreement e _))
  | lam h b ih => exact .lam h (ih _ (extendAgreement e _))
  | app h f a ihf iha => exact .app h (ihf _ e) (iha _ e)

theorem termRebase {k : Nat} {ctx : Nat → Nat} {Γ : List Ty} {t : Term} {a : Ty}
    (h : RawTypedFwd k ctx Γ t a) (dst : Nat → Nat) (e : ContextAgreement k ctx dst) :
    RawTypedFwd k dst Γ t a := by
  induction h generalizing dst with
  | var h => exact .var h
  | lam hA ht ih => exact .lam (kindRebase hA _ e) (ih _ e)
  | app f x ihf ihx => exact .app (ihf _ e) (ihx _ e)
  | gen hk ht ih => exact .gen hk (ih _ (extendAgreement e _))
  | spec f x ih => exact .spec (ih _ e) (kindRebase x _ e)
  | ask f ih => exact .ask (ih _ e)
  | conv t c ih => exact .conv (ih _ e) c

theorem rootAgreement (g : Nat) :
    ContextAgreement (g+2) (context g []) (fun _=>0) := by
  intro i h
  simp [context,kindSortLevel] at h


theorem closedFromFinite {g : Nat} {t : Term} {a : Ty}
    (h : RawTypedFwd (g+2) (context g []) [] t a) :
    RawTypedFwd (g+2) (fun _=>0) [] t a ∧ tmScoped 0 0 t :=
  ⟨termRebase h _ (rootAgreement g),termScoped h⟩

#print axioms kindScoped
#print axioms termScoped
#print axioms closedFromFinite
end NativeQuery.NativeReaderClosedness
