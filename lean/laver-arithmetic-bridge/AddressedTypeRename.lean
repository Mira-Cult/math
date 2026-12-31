import AddressedTypeTranslation

namespace NativeQuery.AddressedTypeRename
open NativeQuery.AddressedTypeTranslation
open Aperture.Tier (Rename rename lift under bump)
open NativeLongAsk (Kind levelKind CN upRen)
open NativeLongAsk.Ty

def ContextMap (g : Nat) (κ κ' : List Nat) (r : Rename) (s : Nat → Nat) :=
  ∀ j, j ≤ g → ∀ i, locate κ' j (r j i) = (locate κ j i).map s

theorem cnRename (s : Nat → Nat) : CN.ren s = CN := rfl

theorem constantRename (j : Nat) (s : Nat → Nat) :
    (constantType j).ren s = constantType j := by
  cases j with
  | zero => exact cnRename s
  | succ j => change NativeLongAsk.Ty.lam _ (CN.ren (upRen s)) = _; rw [cnRename]; rfl

theorem mRename (a : RTy) (s : Nat → Nat) :
    (M a).ren s = M (a.ren s) := by simp [M,NativeLongAsk.Ty.ren,cnRename]

theorem varRename {g : Nat} {κ κ' : List Nat} {r : Rename} {s : Nat → Nat}
    (h : ContextMap g κ κ' r s) (j : Nat) (hj : j ≤ g) (i : Nat) :
    typeVar κ' j (r j i) = (typeVar κ j i).ren s := by
  unfold typeVar
  rw [h j hj i]
  cases e : locate κ j i with
  | none => exact (constantRename _ _).symm
  | some p => rfl

theorem liftMap {g : Nat} {κ κ' : List Nat} {r : Rename} {s : Nat → Nat}
    (h : ContextMap g κ κ' r s) (k : Nat) :
    ContextMap g (k::κ) (k::κ') (lift r k) (upRen s) := by
  intro j hj i
  by_cases e : k = j
  · subst k
    cases i with
    | zero => simp [locate,lift,Aperture.Tier.up,upRen]
    | succ i =>
      simp [locate,lift,Aperture.Tier.up,h j hj i]
      cases locate κ j i <;> rfl
  · simp [locate,lift,e,h j hj i]
    cases locate κ j i <;> rfl

theorem highLiftMap {g : Nat} {κ κ' : List Nat} {r : Rename} {s : Nat → Nat}
    (h : ContextMap g κ κ' r s) (k : Nat) (hk : ¬ k ≤ g) :
    ContextMap g κ κ' (lift r k) s := by
  intro j hj i
  have e : k ≠ j := by omega
  simpa [lift,e] using h j hj i

/-- Exact transport of the single-context value translation under every
simultaneously valid kind-local and single-context renaming. -/
theorem translateRename (g : Nat) (a : ATy) (κ κ' : List Nat) (r : Rename) (s : Nat → Nat)
    (h : ContextMap g κ κ' r s) :
    translate g κ' (rename r a) = (translate g κ a).ren s := by
  induction a generalizing κ κ' r s with
  | ground => exact (cnRename _).symm
  | var i => exact varRename h 0 (Nat.zero_le _) i
  | arr a b ihA ihB =>
    simp only [rename,translate,NativeLongAsk.Ty.ren,mRename]
    rw [ihA _ _ _ _ h,ihB _ _ _ _ h]
  | all j b ih =>
    by_cases hj : j ≤ g
    · simp only [rename,translate,hj,ite_true,NativeLongAsk.Ty.ren]
      rw [ih _ _ _ _ (liftMap h j)]
    · simp only [rename,translate,hj,ite_false]
      exact ih _ _ _ _ (highLiftMap h j hj)
  | app j f a ih =>
    by_cases hj : j+1 ≤ g
    · simp only [rename,translate,hj,ite_true,NativeLongAsk.Ty.ren]
      rw [varRename h (j+1) hj]
      cases j with
      | zero => exact congrArg (NativeLongAsk.Ty.app _) (ih _ _ _ _ h)
      | succ j => exact congrArg (NativeLongAsk.Ty.app _) (congrArg (NativeLongAsk.Ty.lam _) (ih _ _ _ _ (liftMap h j)))
    · simp only [rename,translate,hj,ite_false,cnRename]

theorem bumpMap (g : Nat) (κ : List Nat) (k : Nat) :
    ContextMap g κ (k::κ) (bump k) (·+1) := by
  intro j hj i
  by_cases e : k = j
  · subst k
    simp [locate,bump]
  · simp [locate,bump,e]

theorem translateBump (g : Nat) (κ : List Nat) (k : Nat) (a : ATy) :
    translate g (k::κ) (rename (bump k) a) = (translate g κ a).ren (·+1) :=
  translateRename g a _ _ _ _ (bumpMap _ _ _)

#print axioms translateRename
#print axioms translateBump
end NativeQuery.AddressedTypeRename
