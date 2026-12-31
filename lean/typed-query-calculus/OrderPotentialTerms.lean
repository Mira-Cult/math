import OrderFormation

set_option autoImplicit false
namespace NativeLongAsk
namespace OrderPotential
open OrderFormation

/-- Term context of one dictionary for each kind variable. -/
def dictContext : List Kind → List Ty
  | [] => []
  | k::Δ => dict k (.var 0) :: (dictContext Δ).map (fun a => a.ren (·+1))

theorem dictLookup {Δ : List Kind} {i : Nat} {k : Kind}
    (h : Δ[i]? = some k) : (dictContext Δ)[i]? = some (dict k (.var i)) := by
  induction Δ generalizing i with
  | nil => simp at h
  | cons l Δ ih =>
    cases i with
    | zero =>
      simp at h
      subst l
      rfl
    | succ i =>
      have ha := ih (by simpa using h)
      simp [dictContext, ha, ← dictRen, Ty.ren]

theorem typedRen {Δ : List Kind} {Γ Γ' : List Ty} {t : Term} {a : Ty}
    (h : Typed Δ Γ t a) (r : Nat → Nat)
    (hr : ∀ i A, Γ[i]? = some A → Γ'[r i]? = some A) :
    Typed Δ Γ' (t.ren r) a := by
  induction h generalizing Γ' r with
  | var h => exact .var (hr _ _ h)
  | lam ha hb ih =>
    apply Typed.lam ha
    apply ih
    intro i A hi
    cases i with
    | zero => simpa [upRen] using hi
    | succ i => simpa [upRen] using hr i A (by simpa using hi)
  | app hf ha iff ia => exact .app (iff r hr) (ia r hr)
  | gen h ih =>
    apply Typed.gen
    apply ih
    intro i A hi
    simp at hi
    obtain ⟨B,hB,rfl⟩ := hi
    simp [hr i B hB]
  | spec hf hu ih => exact .spec (ih r hr) hu
  | ask hf ih => exact .ask (ih r hr)
  | conv h eq hb ih => exact .conv (ih r hr) eq hb

theorem pureRen {t : Term} (h : Pure t) (r : Nat → Nat) : Pure (t.ren r) := by
  induction h generalizing r with
  | var => exact .var _
  | lam _ ih => exact .lam (ih (upRen r))
  | app _ _ iff ia => exact .app (iff r) (ia r)
  | gen _ ih => exact .gen (ih r)
  | spec _ ih => exact .spec (ih r)

/-- Pure dictionary combinator at arbitrary kind. The only free
term variables are the dictionary variables for the kind context.
The opaque order dictionary is among those variables. -/
def joinTerm : Ty → Term
  | .var i => .var i
  | .arr a b =>
    let pt := potential (.arr a b)
    .lam pt (.lam pt (.lam (potential a)
      (.app (.app ((joinTerm b).ren (·+3))
        (.app (.var 2) (.var 0))) (.app (.var 1) (.var 0)))))
  | .all k b =>
    let pt := potential (.all k b)
    .lam pt (.lam pt (.gen k (.lam (dict k (.var 0))
      (.app (.app ((joinTerm b).ren (fun | 0 => 0 | i+1 => i+3))
        (.app (.spec (.var 2) (.var 0)) (.var 0)))
        (.app (.spec (.var 1) (.var 0)) (.var 0))))))
  | .lam k b => .gen k (.lam (dict k (.var 0)) (joinTerm b))
  | .app f a => .app (.spec (joinTerm f) (potential a)) (joinTerm a)

theorem joinPure (t : Ty) : Pure (joinTerm t) := by
  induction t with
  | var => exact .var _
  | arr a b ia ib =>
    exact .lam (.lam (.lam (.app (.app (pureRen ib _) (.app (.var _) (.var _))) (.app (.var _) (.var _)))))
  | all k b ih =>
    exact .lam (.lam (.gen (.lam (.app (.app (pureRen ih _) (.app (.spec (.var _)) (.var _))) (.app (.spec (.var _)) (.var _))))))
  | lam k b ih => exact .gen (.lam ih)
  | app f a iff ia => exact .app (.spec iff) ia

theorem upPlug (b : Ty) : (b.ren (upRen (·+1))).plug (.var 0) = b := by
  rw [Ty.plug, Ty.sub_ren]
  have eq : (fun i => (fun | 0 => Ty.var 0 | j+1 => Ty.var j) (upRen (·+1) i)) = Ty.var := by
    funext i
    cases i <;> rfl
  exact (congrArg (fun f => b.sub f) eq).trans (Ty.sub_id b)

theorem dictPlug (k : Kind) (t a : Ty) :
    (dict k t).plug a = dict k (t.plug a) := by
  unfold Ty.plug
  exact (dictSub k t _).symm

theorem arrowDictSpec (k l : Kind) (f a : Ty) :
    (.arr (dict k (.var 0)) (dict l (.app (f.ren (·+1)) (.var 0))) : Ty).plug a =
      .arr (dict k a) (dict l (.app f a)) := by
  change Ty.arr ((dict k (.var 0)).plug a)
    ((dict l (.app (f.ren (·+1)) (.var 0))).plug a) = _
  rw [dictPlug, dictPlug]
  change Ty.arr (dict k a) (dict l (.app ((f.ren (·+1)).plug a) a)) = _
  rw [Ty.plug_lift]

theorem allShiftSpec (k : Kind) (b : Ty) :
    ((.arr (dict k (.var 0)) b : Ty).ren (upRen (·+1))).plug (.var 0) =
      .arr (dict k (.var 0)) b := upPlug _

theorem stepRen {a b : Ty} (h : TyStep a b) (r : Nat → Nat) :
    TyStep (a.ren r) (b.ren r) := by
  induction h generalizing r with
  | beta k b a => rw [Ty.ren_plug]; exact .beta _ _ _
  | arrL h ih => exact .arrL (ih r)
  | arrR h ih => exact .arrR (ih r)
  | all h ih => exact .all (ih (upRen r))
  | lam h ih => exact .lam (ih (upRen r))
  | appL h ih => exact .appL (ih r)
  | appR h ih => exact .appR (ih r)

theorem eqRen {a b : Ty} (h : TyEq a b) (r : Nat → Nat) :
    TyEq (a.ren r) (b.ren r) := by
  induction h with
  | refl => exact .refl _
  | edge h => exact .edge (stepRen h r)
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

theorem eqArrL {a b : Ty} (c : Ty) (h : TyEq a b) : TyEq (Ty.arr a c) (Ty.arr b c) := by
  induction h with
  | refl => exact .refl _
  | edge h => exact .edge (.arrL h)
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

theorem eqArrR {a b : Ty} (c : Ty) (h : TyEq a b) : TyEq (Ty.arr c a) (Ty.arr c b) := by
  induction h with
  | refl => exact .refl _
  | edge h => exact .edge (.arrR h)
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

theorem eqAll {a b : Ty} (k : Kind) (h : TyEq a b) : TyEq (Ty.all k a) (Ty.all k b) := by
  induction h with
  | refl => exact .refl _
  | edge h => exact .edge (.all h)
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

theorem eqAppL {a b : Ty} (c : Ty) (h : TyEq a b) : TyEq (Ty.app a c) (Ty.app b c) := by
  induction h with
  | refl => exact .refl _
  | edge h => exact .edge (.appL h)
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

theorem dictEq (k : Kind) {a b : Ty} (h : TyEq a b) : TyEq (dict k a) (dict k b) := by
  induction k generalizing a b with
  | star =>
    exact .trans (eqArrL (.arr a a) h)
      (eqArrR b (.trans (eqArrL a h) (eqArrR b h)))
  | arr k l ik il =>
    exact eqAll k (eqArrR (dict k (.var 0))
      (il (eqAppL (.var 0) (eqRen h (·+1)))))

theorem joinTyped {Δ : List Kind} {t : Ty} {k : Kind} (h : Kinded Δ t k) :
    Typed Δ (dictContext Δ) (joinTerm t) (dict k (potential t)) := by
  induction h with
  | var h => exact .var (dictLookup h)
  | arr ha hb ia ib =>
    rename_i Δ a b
    let af := potential a
    let bf := potential b
    have j : Typed Δ (af :: (.arr af bf) :: (.arr af bf) :: dictContext Δ)
        ((joinTerm b).ren (·+3)) (dict .star bf) :=
      typedRen ib (·+3) (by intro i A hi; simpa using hi)
    exact .lam (potentialKinded (.arr ha hb))
      (.lam (potentialKinded (.arr ha hb))
        (.lam (potentialKinded ha)
          (.app (.app j (.app (.var rfl) (.var rfl))) (.app (.var rfl) (.var rfl)))))
  | all h ih =>
    rename_i Δ k b
    let pt := potential (.all k b)
    let d := dict k (.var 0)
    let C := d :: pt.ren (·+1) :: pt.ren (·+1) :: (dictContext Δ).map (fun a=>a.ren (·+1))
    have j : Typed (k::Δ) C
        ((joinTerm b).ren (fun | 0 => 0 | i+1 => i+3))
        (dict .star (potential b)) := by
      apply typedRen ih
      intro i A hi
      cases i with
      | zero => simpa [dictContext, C, d] using hi
      | succ i => simpa [dictContext, C] using hi
    have vf : Typed (k::Δ) C (.var 2) (pt.ren (·+1)) := .var rfl
    have vh : Typed (k::Δ) C (.var 1) (pt.ren (·+1)) := .var rfl
    have vd : Typed (k::Δ) C (.var 0) d := .var rfl
    have sf : Typed (k::Δ) C (.spec (.var 2) (.var 0))
        (.arr d (potential b)) := by
      rw [← allShiftSpec k (potential b)]
      exact .spec vf (.var rfl)
    have sh : Typed (k::Δ) C (.spec (.var 1) (.var 0))
        (.arr d (potential b)) := by
      rw [← allShiftSpec k (potential b)]
      exact .spec vh (.var rfl)
    exact .lam (potentialKinded (.all h))
      (.lam (potentialKinded (.all h)) (.gen (.lam (dictKinded (.var rfl))
        (.app (.app j (.app sf vd)) (.app sh vd)))))
  | lam h ih =>
    rename_i Δ k b l
    have e : TyEq (.app ((potential (.lam k b)).ren (·+1)) (.var 0)) (potential b) := by
      have e' := TyEq.edge (TyStep.beta k ((potential b).ren (upRen (·+1))) (.var 0))
      rw [upPlug] at e'
      exact e'
    have kv : Kinded (k::Δ) (.var 0) k := .var rfl
    have hk := dictKinded (Kinded.app (kindWeak (potentialKinded (Kinded.lam h)) k) kv)
    exact .gen (.lam (dictKinded (.var rfl)) (.conv ih (dictEq l e.symm) hk))
  | app hf ha iff ia =>
    rename_i Δ f a k l
    change Typed Δ (dictContext Δ)
      (.app (.spec (joinTerm f) (potential a)) (joinTerm a))
      (dict l (.app (potential f) (potential a)))
    have f' := Typed.spec iff (potentialKinded ha)
    rw [arrowDictSpec] at f'
    exact .app f' ia

#print axioms joinTyped
#print axioms joinPure
end OrderPotential
end NativeLongAsk
