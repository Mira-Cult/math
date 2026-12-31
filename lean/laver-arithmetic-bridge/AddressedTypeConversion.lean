import AddressedTypeSubstitution

namespace NativeQuery.AddressedTypeConversion
open NativeQuery.AddressedTypeTranslation NativeQuery.AddressedTypeRename NativeQuery.AddressedTypeSubstitution
open Aperture.Tier (Rename rename lift under bump raised operand argOperand localCut lower splice inst)
open NativeLongAsk (Kind levelKind CN upRen TyStep)
open NativeLongAsk.FinitePlan.Numeric
open NativeLongAsk.Ty

theorem transFwd {a b c : RTy} (h : RawTyFwd a b) (h' : RawTyFwd b c) : RawTyFwd a c := by
  induction h with
  | refl => exact h'
  | step e _ ih => exact .step e (ih h')

theorem arrL {a a' : RTy} (h : RawTyFwd a a') (b : RTy) :
    RawTyFwd (.arr a b) (.arr a' b) := by
  induction h with
  | refl => exact .refl _
  | step e _ ih => exact .step (.arrL e) ih

theorem arrR (a : RTy) {b b' : RTy} (h : RawTyFwd b b') :
    RawTyFwd (.arr a b) (.arr a b') := by
  induction h with
  | refl => exact .refl _
  | step e _ ih => exact .step (.arrR e) ih

theorem arrBoth {a a' b b' : RTy} (h : RawTyFwd a a') (h' : RawTyFwd b b') :
    RawTyFwd (.arr a b) (.arr a' b') :=
  transFwd (arrL h b) (arrR a' h')

theorem allFwd (k : Kind) {a b : RTy} (h : RawTyFwd a b) :
    RawTyFwd (.all k a) (.all k b) := by
  induction h with
  | refl => exact .refl _
  | step e _ ih => exact .step (.all e) ih

theorem lamFwd (k : Kind) {a b : RTy} (h : RawTyFwd a b) :
    RawTyFwd (.lam k a) (.lam k b) := by
  induction h with
  | refl => exact .refl _
  | step e _ ih => exact .step (.lam e) ih

theorem appFwd (f : RTy) {a b : RTy} (h : RawTyFwd a b) :
    RawTyFwd (.app f a) (.app f b) := by
  induction h with
  | refl => exact .refl _
  | step e _ ih => exact .step (.appR e) ih

theorem mFwd {a b : RTy} (h : RawTyFwd a b) : RawTyFwd (M a) (M b) :=
  arrR _ (arrL (arrL h _) _)

def ActCompatible (g j : Nat) (act : ATy → ATy → ATy) :=
  ∀ k, j = k+1 → ∀ κ a v,
    RawTyFwd (.app (argument g κ j a) (argument g κ k v))
        (translate g κ (act a v))

/-- Simultaneous substitution in the native type is reduced by forward
beta steps to hereditary substitution in the actual addressed type.
The proof is structural except for the active family callback. -/
theorem spliceFwd (g j : Nat) (hj : j ≤ g) (act : ATy → ATy → ATy)
    (hact : ActCompatible g j act) (t : ATy) (κ κ' : List Nat)
    (c : Nat) (a : ATy) (σ : Nat → RTy) (h : SubMap g κ κ' j c a σ) :
    RawTyFwd ((translate g κ t).sub σ) (translate g κ' (splice j act c a t)) := by
  induction t generalizing κ κ' c a σ with
  | ground => exact .refl _
  | var i =>
    change RawTyFwd ((typeVar κ 0 i).sub σ) _
    rw [h 0 (Nat.zero_le _) i]
    by_cases e : j=0
    · subst j
      simp only [splice,ite_true]
      by_cases he : c=i
      · simp [he,argument]; exact .refl _
      · simp [he,translate]; exact .refl _
    · simp [splice,e,translate]; exact .refl _
  | arr t u ihT ihU =>
    simp only [translate,splice,NativeLongAsk.Ty.sub,mSub]
    exact arrBoth (ihT _ _ _ _ _ h) (mFwd (ihU _ _ _ _ _ h))
  | all k u ih =>
    by_cases hk : k ≤ g
    · simp only [translate,splice,hk,ite_true,NativeLongAsk.Ty.sub]
      exact allFwd _ (ih _ _ _ _ _ (liftSubMap h k))
    · simp only [translate,splice,hk,ite_false]
      exact ih _ _ _ _ _ (highSubMap h k hk hj)
  | app k f u ih =>
    by_cases hk : k+1 ≤ g
    · let v := splice j act (localCut j c k) (argOperand j a k) u
      have hf : RawTyFwd ((argument g κ k u).sub σ) (argument g κ' k v) := by
        cases k with
        | zero => exact ih _ _ _ _ _ h
        | succ k => exact lamFwd _ (ih _ _ _ _ _ (liftSubMap h k))
      change RawTyFwd ((translate g κ (.app k f u)).sub σ) _
      have src : translate g κ (.app k f u) =
          .app (typeVar κ (k+1) f) (argument g κ k u) := by
        simp only [translate,hk,ite_true,argument]
      rw [src,NativeLongAsk.Ty.sub,h (k+1) hk f]
      by_cases e : j = k+1
      · subst j
        by_cases he : c=f
        · subst c
          simp only [ite_true,splice]
          exact transFwd (appFwd _ hf) (hact k rfl κ' a v)
        · simp only [ite_true,ite_eq_right he,splice,translate,hk]
          exact appFwd _ hf
      · simp only [ite_eq_right e,splice,translate,hk,ite_true]
        exact appFwd _ hf
    · have ne : j ≠ k+1 := by omega
      simp only [translate,splice,hk,ite_false,cnSub,ite_eq_right ne]
      exact .refl _

/-- Paper equation (B) as the actual forward TyStep closure, at every
finite retained kind and arbitrary surrounding single context. -/
theorem instFwd (g j : Nat) (hj : j ≤ g) (a t : ATy) (κ : List Nat) :
    RawTyFwd ((translate g (j::κ) t).plug (argument g κ j a))
      (translate g κ (inst j 0 a t)) := by
  induction j generalizing a t κ with
  | zero =>
    unfold NativeLongAsk.Ty.plug inst
    exact spliceFwd g 0 hj (fun a _ => a) (by intro k e; omega) t (0::κ) κ 0 a _
      (headSubMap _ _ _ _)
  | succ j ih =>
    unfold NativeLongAsk.Ty.plug inst
    apply spliceFwd g (j+1) hj (fun a v => inst j 0 v a) _ t ((j+1)::κ) κ 0 a _
      (headSubMap _ _ _ _)
    intro k e κ a v
    have ek : k = j := by omega
    subst k
    change RawTyFwd (.app (.lam (levelKind j) (translate g (j::κ) a))
      (argument g κ j v)) (translate g κ (inst j 0 v a))
    exact .step (.beta ..) (ih (by omega) v a κ)

#print axioms spliceFwd
#print axioms instFwd
end NativeQuery.AddressedTypeConversion
