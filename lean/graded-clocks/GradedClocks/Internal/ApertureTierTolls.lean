import GradedClocks.Internal.ApertureTierKeep

/-! Fixed numerical and recursion templates. Only their type arguments
matter for retained cost, not the surrounding term environment. -/
namespace Aperture.Tier.Native.Meter
open Aperture.Pure (S)
open Ask
variable {Γ Δ : List Ty} {m n : S} {a b : Ty} {g j : Nat}

theorem wtStep (a : Ty) : weight (Step a) = pad a + 16 := by
  rw [Step,wtArr,wtN,wtM]; unfold pad; rw [wtReturn]; unfold pad; omega
theorem wtSelect (a : Ty) : weight (Select a) = pad a + 11 := by
  rw [Select,wtArr,wtN,wtArr,wtM]; unfold pad; omega
theorem wtPack (a : Ty) : weight (Pack a) = pad a + 12 := by
  rw [Pack,wtArr,wtSelect,wtM]; omega
theorem wtRec (a : Ty) :
    weight (.arr a (.arr (Step a) (.arr N (M a)))) = pad a + 20 := by
  rw [wtArr,wtArr,wtStep,wtArr,wtN,wtM]; unfold pad; omega

variable (c : Bool)
theorem extraNum (a : Ty) : extra c 0 a (.arr (.arr (.var 0) (.var 0))
    (.arr (.var 0) (.var 0))) = fee c (weight a + 6) := by
  cases c
  · let u := Ty.arr (.arr (.var 0) (.var 0)) (.arr (.var 0) (.var 0))
    have e : Scan.ht (inst 0 0 (V a) (V u)) = weight a + 6 := by
      rw [V,← encodeInst]
      change weight (.arr (.arr a a) (.arr a a)) = _
      rw [wtArr,wtArr]; omega
    refine Nat.le_antisymm (Scan.Small.zero (a := V a) (u := V u)
      (by change weight a ≤ weight a + 6; omega) (Nat.le_of_eq e)) ?_
    exact Nat.le_trans (Nat.le_of_eq e.symm) (Scan.Req.bounds (j := 0) (c := 0) (a := V a) (u := V u)
      (Nat.le_refl _)).2.2
  · rfl

@[simp] theorem keepN (a : Ty) (d : CBV g Γ m N) :
    keep c (specializeNum a d) = max (fee c (weight a + 6)) (keep c d) := by
  unfold specializeNum
  erw [keepSpec,extraNum]; rfl

@[simp] theorem keepZero (Γ : List Ty) : keep c (zeroTyped (g := g) Γ) = fee c 7 := by
  unfold zeroTyped
  erw [keepGen,keepLam,keepLam,keepVar]
  cases c <;> rfl

@[simp] theorem keepSucc (Γ : List Ty) : keep c (succTyped (g := g) Γ) = fee c 10 := by
  unfold succTyped
  erw [keepLam,keepGen,keepLam,keepLam,keepApp,keepVar,keepApp,keepApp,keepN,keepVar,keepVar,keepVar]
  cases c <;> rfl

theorem keepAdvance (Γ : List Ty) (a : Ty) :
    keep c (advanceTyped (g := g) Γ a) = fee c (pad a + 16) := by
  unfold advanceTyped
  erw [keepLam,keepSeq,keepApp,keepVar,keepVar,keepLam,keepApp,keepVar,keepVar]
  cases c
  · simp only [wrk,fee,Bool.false_eq_true,ite_false,wtN,wtM,wtArr,pad]
    omega
  · rfl

theorem keepStep (Γ : List Ty) (a : Ty) :
    keep c (stepTyped (g := g) Γ a) = fee c (pad a + 16) := by
  unfold stepTyped
  erw [keepLam,keepLam,keepApp,keepVar,keepLam,keepLam,keepApp,keepApp,keepVar,keepApp,
    keepSucc,keepVar,keepSeq,keepVar,keepAdvance]
  cases c
  · simp only [wrk,fee,Bool.false_eq_true,ite_false,wtPack,wtSelect,wtN,wtM,wtArr,pad]
    apply Nat.le_antisymm
    · simp only [Nat.max_le]; repeat' constructor <;> omega
    · repeat' first | exact Nat.le_max_right _ _ | refine Nat.le_trans ?_ (Nat.le_max_right _ _)
  · rfl

theorem keepPair (Γ : List Ty) (a : Ty) :
    keep c (pairTyped (g := g) Γ a) = fee c (pad a + 18) := by
  unfold pairTyped
  erw [keepLam,keepLam,keepLam,keepApp,keepApp,keepVar,keepVar,keepVar]
  cases c
  · simp only [wrk,fee,Bool.false_eq_true,ite_false,wtPack,wtSelect,wtN,wtM,wtArr,pad]
    apply Nat.le_antisymm
    · simp only [Nat.max_le]; repeat' constructor <;> omega
    · refine Nat.le_trans ?_ (Nat.le_max_left _ _)
      omega
  · rfl

theorem keepRec (Γ : List Ty) (a : Ty) :
    keep c (recTyped (g := g) Γ a) = fee c (pad a + 20) := by
  unfold recTyped
  erw [keepLam,keepLam,keepLam,keepApp,keepApp,keepApp]
  have h : keep c (a := .arr (.arr (Pack a) (Pack a)) (.arr (Pack a) (.arr (Select a) (M a))))
      (specializeNum (g:=g) (Γ := N::Step a::a::Γ) (Pack a) (.var (i := 0) rfl)) =
      max (fee c (weight (Pack a)+6)) (wrk c N) :=
    (keepN c (Pack a) _).trans (congrArg _ (keepVar _ _))
  rw [h]
  erw [keepStep,keepApp,
    keepApp,keepPair,keepZero,keepReturn,keepVar,keepLam,keepLam,keepVar]
  cases c
  · simp only [wrk,fee,Bool.false_eq_true,ite_false]
    erw [wtRec]
    apply Nat.max_eq_left
    simp only [wtStep,wtPack,wtM,wtN,wtArr,pad,Nat.max_le]
    repeat' constructor <;> omega
  · rfl

end Aperture.Tier.Native.Meter
