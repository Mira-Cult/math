import AddressedTypeRename
import NativeSubstitutionLaws
import NativeRawForwardBridge

namespace NativeQuery.AddressedTypeSubstitution
open NativeQuery.AddressedTypeTranslation NativeQuery.AddressedTypeRename
open Aperture.Tier (Rename rename lift under bump raised operand argOperand localCut lower splice inst)
open NativeLongAsk (Kind levelKind CN upRen TyStep)
open NativeLongAsk.FinitePlan.Numeric
open NativeLongAsk.Ty

theorem argumentRename {g : Nat} {κ κ' : List Nat} {r : Rename} {s : Nat → Nat}
    (h : ContextMap g κ κ' r s) (j : Nat) (a : ATy) :
    argument g κ' j (rename (under r j) a) = (argument g κ j a).ren s := by
  cases j with
  | zero => exact translateRename _ _ _ _ _ _ h
  | succ j =>
    exact congrArg (NativeLongAsk.Ty.lam _) (translateRename _ _ _ _ _ _ (liftMap h j))

theorem argumentBump (g : Nat) (κ : List Nat) (j k : Nat) (a : ATy) :
    argument g (k::κ) j (operand j k a) = (argument g κ j a).ren (·+1) :=
  argumentRename (bumpMap g κ k) j a

theorem argumentHigh (g : Nat) (κ : List Nat) (j k : Nat) (a : ATy) (hk : ¬ k ≤ g) :
    argument g κ j (operand j k a) = argument g κ j a := by
  have h : ContextMap g κ κ (bump k) id := by
    intro l hl i
    have ne : k ≠ l := by omega
    simp [bump,ne]
  exact (argumentRename h j a).trans (ren_id _)

theorem constantSub (j : Nat) (s : Nat → RTy) :
    (constantType j).sub s = constantType j := by
  cases j <;> rfl

theorem cnSub (s : Nat → RTy) : CN.sub s = CN := rfl

theorem mSub (a : RTy) (s : Nat → RTy) :
    (M a).sub s = M (a.sub s) := by simp [M,NativeLongAsk.Ty.sub,cnSub]

def SubMap (g : Nat) (κ κ' : List Nat) (j c : Nat) (a : ATy) (σ : Nat → RTy) :=
  ∀ l, l ≤ g → ∀ i,
    (typeVar κ l i).sub σ =
      if j = l then
        if c = i then argument g κ' j a else typeVar κ' l (lower c i)
      else typeVar κ' l i

theorem bumpEq (j k c i : Nat) : raised j c k = bump k j i ↔ c = i := by
  unfold raised bump
  by_cases e : j = k
  · subst k; simp
  · have e' : k ≠ j := Ne.symm e
    simp [e,e']

theorem lowerBump (j k c i : Nat) :
    lower (raised j c k) (bump k j i) = bump k j (lower c i) := by
  by_cases e : j = k
  · subst k
    simp [raised,bump,lower]
    -- the simplified equality compares the same cut on successor indices
    by_cases h : c < i
    · simp [h]; omega
    · simp [h]
  · have e' : k ≠ j := Ne.symm e
    simp [raised,bump,e,e']

/-- The exact lifted substitution relation under any retained explicit
or implicit name binder. -/
theorem liftSubMap {g : Nat} {κ κ' : List Nat} {j c : Nat} {a : ATy} {σ : Nat → RTy}
    (h : SubMap g κ κ' j c a σ) (k : Nat) :
    SubMap g (k::κ) (k::κ') j (raised j c k) (operand j k a) (upSub σ) := by
  intro l hl i
  have bumped (m : Nat) :
      (typeVar (k::κ) l (bump k l m)).sub (upSub σ) =
        if j=l then
          if raised j c k = bump k l m then argument g (k::κ') j (operand j k a)
          else typeVar (k::κ') l (lower (raised j c k) (bump k l m))
        else typeVar (k::κ') l (bump k l m) := by
    rw [varRename (bumpMap g κ k) l hl,sub_lift,h l hl m]
    by_cases e : j = l
    · subst l
      simp only [ite_true]
      by_cases he : c = m
      · rw [ite_eq_left he,ite_eq_left ((bumpEq _ _ _ _).mpr he),argumentBump]
      · rw [ite_eq_right he,ite_eq_right (fun f => he ((bumpEq _ _ _ _).mp f)),
          lowerBump,varRename (bumpMap g κ' k) j hl]
    · simp only [ite_eq_right e]
      exact (varRename (bumpMap g κ' k) l hl m).symm
  by_cases e : k = l
  · subst l
    cases i with
    | zero =>
      have h0 (v : List Nat) : typeVar (k::v) k 0 = .var 0 := by simp [typeVar,locate]
      rw [h0,sub]
      by_cases e : j = k
      · subst j
        simp [h0,raised,lower,upSub]
      · simp [e,h0,upSub]
    | succ m =>
      simpa [bump] using bumped m
  · simpa [bump,e] using bumped i

/-- If a binder is deleted by grade pruning, its separate kind-local
indices do not affect the native substitution. -/
theorem highSubMap {g : Nat} {κ κ' : List Nat} {j c : Nat} {a : ATy} {σ : Nat → RTy}
    (h : SubMap g κ κ' j c a σ) (k : Nat) (hk : ¬ k ≤ g) (hj : j ≤ g) :
    SubMap g κ κ' j (raised j c k) (operand j k a) σ := by
  intro l hl i
  have ne : j ≠ k := by omega
  rw [show raised j c k = c from by simp [raised,ne],argumentHigh _ _ _ _ _ hk]
  exact h l hl i

theorem headSubMap (g : Nat) (κ : List Nat) (j : Nat) (a : ATy) :
    SubMap g (j::κ) κ j 0 a (fun | 0 => argument g κ j a | n+1 => .var n) := by
  intro l hl i
  have bumped (m : Nat) :
      (typeVar (j::κ) l (bump j l m)).sub
        (fun | 0 => argument g κ j a | n+1 => .var n) = typeVar κ l m := by
    rw [varRename (bumpMap g κ j) l hl]
    exact plug_lift _ _
  by_cases e : j = l
  · subst l
    cases i with
    | zero => simp [typeVar,locate,sub]
    | succ m =>
      simpa [bump,lower] using bumped m
  · simpa [bump,e] using bumped i

#print axioms liftSubMap
#print axioms headSubMap
end NativeQuery.AddressedTypeSubstitution
