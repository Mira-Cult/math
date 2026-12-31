import OrderPotentialFormation

set_option autoImplicit false
namespace NativeLongAsk
namespace OrderPotential
open OrderFormation

/-- Type renaming preserves actual term typing. -/
theorem typedTyRen {Δ Δ' : List Kind} {Γ : List Ty} {t : Term} {a : Ty}
    (h : Typed Δ Γ t a) (r : Nat → Nat)
    (hr : ∀ i k, Δ[i]? = some k → Δ'[r i]? = some k) :
    Typed Δ' (Γ.map (fun a=>a.ren r)) (t.tyRen r) (a.ren r) := by
  induction h generalizing Δ' r with
  | var h => exact .var (by simp [h])
  | lam ha hb ih => exact .lam (kindRen ha r hr) (ih r hr)
  | app hf ha iff ia => exact .app (iff r hr) (ia r hr)
  | @gen Δ Γ k b m h ih =>
    apply Typed.gen
    have hh := ih (Δ' := k::Δ') (upRen r) (by
      intro i k hi
      cases i with
      | zero => simpa [upRen] using hi
      | succ i => simpa [upRen] using hr i k (by simpa using hi))
    have eq : (fun a : Ty => (a.ren (·+1)).ren (upRen r)) =
        (fun a : Ty => (a.ren r).ren (·+1)) := by
      funext a
      rw [Ty.ren_comp, Ty.ren_comp]
      rfl
    simpa only [List.map_map, Function.comp_def, eq] using hh
  | spec hf hu ih =>
    rw [Ty.ren_plug]
    exact .spec (ih r hr) (kindRen hu r hr)
  | ask hf ih =>
    exact .ask (ih r hr)
  | conv h eq hb ih =>
    exact .conv (ih r hr) (eqRen eq r) (kindRen hb r hr)

theorem pureTyRen {t : Term} (h : Pure t) (r : Nat → Nat) : Pure (t.tyRen r) := by
  induction h generalizing r with
  | var => exact .var _
  | lam _ ih => exact .lam (ih r)
  | app _ _ iff ia => exact .app (iff r) (ia r)
  | gen _ ih => exact .gen (ih (upRen r))
  | spec _ ih => exact .spec (ih r)

theorem pureSub {t : Term} (h : Pure t) (f : Nat → Term) (hf : ∀ i, Pure (f i)) :
    Pure (t.sub f) := by
  induction h generalizing f with
  | var i => exact hf i
  | lam _ ih =>
    apply Pure.lam
    apply ih
    intro i
    cases i with
    | zero => exact .var 0
    | succ i => exact pureRen (hf i) (·+1)
  | app _ _ iff ia => exact .app (iff f hf) (ia f hf)
  | gen _ ih =>
    exact .gen (ih _ (fun i=>pureTyRen (hf i) (·+1)))
  | spec _ ih => exact .spec (ih f hf)

theorem typedSub {Δ : List Kind} {Γ Γ' : List Ty} {t : Term} {a : Ty}
    (h : Typed Δ Γ t a) (f : Nat → Term)
    (hf : ∀ i A, Γ[i]? = some A → Typed Δ Γ' (f i) A) :
    Typed Δ Γ' (t.sub f) a := by
  induction h generalizing Γ' f with
  | var h => exact hf _ _ h
  | lam ha hb ih =>
    apply Typed.lam ha
    apply ih
    intro i A hi
    cases i with
    | zero => exact .var hi
    | succ i =>
      have h' := hf i A (by simpa using hi)
      exact typedRen h' (·+1) (fun i t ht=>by simpa using ht)
  | app hf ha iff ia => exact .app (iff f hf) (ia f hf)
  | gen h ih =>
    apply Typed.gen
    apply ih
    intro i A hi
    simp at hi
    obtain ⟨B,hB,rfl⟩ := hi
    exact typedTyRen (hf i B hB) (·+1) (fun i k hi=>by simpa using hi)
  | spec hf ha ih => exact .spec (ih f hf) ha
  | ask hf ih => exact .ask (ih f hf)
  | conv h eq hb ih => exact .conv (ih f hf) eq hb

/-- Potential Church numeral transport nu(n). The extra join dictionary
is ignored, and the actual numeral is specialized at the new type. -/
def numLift (t : Term) : Term :=
  .gen .star (.lam (dict .star (.var 0))
    (.spec ((t.tyRen (·+1)).ren (·+1)) (.var 0)))

theorem numLiftTyped {Δ : List Kind} {Γ : List Ty} {t : Term}
    (h : Typed Δ Γ t CN) : Typed Δ Γ (numLift t) (potential CN) := by
  have ht := typedTyRen h (·+1) (Δ' := .star::Δ) (fun i k hi=>by simpa using hi)
  have ht' : Typed (.star::Δ)
      (dict .star (.var 0) :: Γ.map (fun a=>a.ren (·+1)))
      ((t.tyRen (·+1)).ren (·+1)) CN :=
    typedRen ht (·+1) (fun i A hi=>by simpa using hi)
  exact .gen (.lam (dictKinded (.var rfl)) (.spec ht' (.var rfl)))

theorem numLiftPure {t : Term} (h : Pure t) : Pure (numLift t) :=
  .gen (.lam (.spec (pureRen (pureTyRen h _) _)))

end OrderPotential

#print axioms OrderPotential.typedSub
#print axioms OrderPotential.numLiftTyped
end NativeLongAsk
