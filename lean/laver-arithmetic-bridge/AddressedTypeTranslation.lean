import AddressedGradePrune
import NativeRawForwardBridge

/-! A concrete single de Bruijn type context for the addressed
calculus. Every retained kind-local index is translated to the
position of that occurrence of its kind. Free names are closed by
constant Church-numeral-valued long operands, not by new free types.
The exact value/computation types in the paper are used. -/
namespace NativeQuery.AddressedTypeTranslation
open NativeLongAsk.FinitePlan.Numeric
open NativeLongAsk (Kind levelKind CN)
abbrev ATy := Aperture.Tier.Ty
abbrev RTy := NativeLongAsk.Ty

def context (g : Nat) (κ : List Nat) (i : Nat) : Nat := κ[i]?.getD (g+2)

def locate : List Nat → Nat → Nat → Option Nat
  | [], _, _ => none
  | k::κ,j,i =>
    if k = j then
      match i with
      | 0 => some 0
      | i+1 => (locate κ j i).map Nat.succ
    else (locate κ j i).map Nat.succ

theorem contextCons (g j : Nat) (κ : List Nat) :
    context g (j::κ) = setExtend j (context g κ) := by
  funext i; cases i <;> rfl

theorem located {κ : List Nat} {j i p : Nat} (h : locate κ j i = some p) :
    κ[p]? = some j := by
  induction κ generalizing i p with
  | nil => simp [locate] at h
  | cons k κ ih =>
    simp only [locate] at h
    split at h
    next hk =>
      subst k
      cases i with
      | zero => simp at h; subst p; rfl
      | succ i =>
        cases e : locate κ j i with
        | none => simp [e] at h
        | some q =>
          simp [e] at h; subst p
          exact ih e
    next hk =>
      cases e : locate κ j i with
      | none => simp [e] at h
      | some q =>
        simp [e] at h; subst p
        exact ih e

def constantType : Nat → RTy
  | 0 => CN
  | n+1 => .lam (levelKind n) CN

def typeVar (κ : List Nat) (j i : Nat) : RTy :=
  match locate κ j i with
  | some p => .var p
  | none => constantType j

def M (a : RTy) : RTy := .arr CN (.arr (.arr a (.arr CN CN)) CN)

def translate (g : Nat) (κ : List Nat) : ATy → RTy
  | .ground => CN
  | .var i => typeVar κ 0 i
  | .arr a b => .arr (translate g κ a) (M (translate g κ b))
  | .all j b => if j ≤ g then .all (levelKind j) (translate g (j::κ) b)
    else translate g κ b
  | .app j f a => if j+1 ≤ g then
    .app (typeVar κ (j+1) f)
      (match j with
       | 0 => translate g κ a
       | k+1 => .lam (levelKind k) (translate g (k::κ) a))
    else CN

def argument (g : Nat) (κ : List Nat) (j : Nat) (a : ATy) : RTy :=
  match j with
  | 0 => translate g κ a
  | k+1 => .lam (levelKind k) (translate g (k::κ) a)

theorem kindAdmitted (g j : Nat) (h : j ≤ g) :
    (kindSort j).level < g+2 := by rw [kindSortLevel]; omega

theorem cnKind (g : Nat) (ctx : Nat → Nat) : RawLongTy (g+2) ctx CN 0 := by
  unfold CN
  apply RawLongTy.all (kindAdmitted g 0 (Nat.zero_le g))
  have hv : RawLongTy (g+2) (setExtend 0 ctx) (.var 0) 0 :=
    .var rfl (kindAdmitted g 0 (Nat.zero_le g))
  exact .arr (.arr hv hv) (.arr hv hv)

theorem constantKind (g j : Nat) (ctx : Nat → Nat) (h : j ≤ g) :
    RawLongTy (g+2) ctx (constantType j) j := by
  cases j with
  | zero => exact cnKind _ _
  | succ j => exact .lam (kindAdmitted _ _ h) (cnKind _ _)

theorem variableKind (g j i : Nat) (κ : List Nat) (h : j ≤ g) :
    RawLongTy (g+2) (context g κ) (typeVar κ j i) j := by
  unfold typeVar
  cases e : locate κ j i with
  | none => exact constantKind _ _ _ h
  | some p =>
    exact .var (by simp [context,located e]) (kindAdmitted _ _ h)

theorem mKind {g : Nat} {ctx : Nat → Nat} {a : RTy}
    (h : RawLongTy (g+2) ctx a 0) : RawLongTy (g+2) ctx (M a) 0 := by
  unfold M
  exact .arr (cnKind _ _) (.arr (.arr h (.arr (cnKind _ _) (cnKind _ _))) (cnKind _ _))

theorem translateKind (g : Nat) (a : ATy) (κ : List Nat) :
    RawLongTy (g+2) (context g κ) (translate g κ a) 0 := by
  induction a generalizing κ with
  | ground => exact cnKind _ _
  | var i => exact variableKind _ _ _ _ (Nat.zero_le g)
  | arr a b ihA ihB => exact .arr (ihA κ) (mKind (ihB κ))
  | all j b ih =>
    unfold translate
    split
    next h =>
      apply RawLongTy.all (kindAdmitted _ _ h)
      rw [←contextCons]
      exact ih _
    next _ => exact ih _
  | app j f a ih =>
    unfold translate
    split
    next h =>
      apply RawLongTy.app (kindAdmitted _ _ h) (variableKind _ _ _ _ h)
      cases j with
      | zero => exact ih _
      | succ j =>
        apply RawLongTy.lam (kindAdmitted _ _ (by omega))
        rw [←contextCons]
        exact ih _
    next _ => exact cnKind _ _

theorem argumentKind (g j : Nat) (a : ATy) (κ : List Nat) (h : j ≤ g) :
    RawLongTy (g+2) (context g κ) (argument g κ j a) j := by
  cases j with
  | zero => exact translateKind _ _ _
  | succ j =>
    apply RawLongTy.lam (kindAdmitted _ _ h)
    rw [←contextCons]
    exact translateKind _ _ _

#print axioms located
#print axioms translateKind
#print axioms argumentKind
end NativeQuery.AddressedTypeTranslation
