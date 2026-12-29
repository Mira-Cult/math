import OperationalCommon.WOCompose.StockSponsorLiveWOCompose


/-!
**Search terms** · literal fresh-variable lifting past all occupied slots
is identity | discharge the fresh real of a finite recursion table
and carry its specification beneath new numbers.
-/
namespace StockSponsor.Live.WOEditor
open Z3Source Aperture
open Aperture.Bridge (PR test)


namespace Tile

open Names (numeral quoteVec fill slot assign tag)
open Formula (represent terms Terms TermOK)
open Bridge (cons)
variable {c : Ctx} {Γ Δ : List Fm} {A B C : Fm} {s : SortTy}
  {n m r i j k : Nat} {x y z : NumTm}

theorem noNum (x : NumTm) (h : x.wf c = true) : x.lift (c.depth .nat) = x := by
  induction x with
  | var i =>
    have l : i < c.depth .nat := of_decide_eq_true (Bool.and_eq_true_iff.mp h).2
    rw [NumTm.lift,ite_eq_right (Nat.not_le_of_gt l)]
  | zero => rfl
  | succ x ih => exact congrArg NumTm.succ (ih h)
  | add x y a b | mul x y a b =>
    simp only [NumTm.wf,Bool.and_eq_true] at h
    simp only [NumTm.lift,a h.1,b h.2]

theorem frozenArg {t : SortTy} {u : Tm} (h : u.has c t = true) :
    u.lift s (c.depth s) = u := by
  cases u with
  | num x =>
    cases s with
    | nat => exact congrArg Tm.num (noNum x (Bool.and_eq_true_iff.mp h).1)
    | set _ => rfl
  | setVar t i =>
    have l : i < c.depth (.set t) := of_decide_eq_true
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2
    rw [Tm.lift,ite_eq_right]
    rintro ⟨rfl,f⟩
    exact Nat.not_le_of_gt l f

theorem frozen (e : c.allows s = true) (h : A.wf c = true) :
    A.lift s (c.depth s) = A := by
  induction A generalizing c with
  | bot => rfl
  | eq | mem =>
    simp only [Fm.wf,Bool.and_eq_true] at h
    simp only [Fm.lift,frozenArg h.1.2,frozenArg h.2]
  | neg x a => exact congrArg Fm.neg (a e h)
  | and _ _ a b | imp _ _ a b | or _ _ a b =>
    simp only [Fm.wf,Bool.and_eq_true] at h
    simp only [Fm.lift,a e h.1,b e h.2]
  | all t x a | ex t x a =>
    have l := a (c := c.push t) ((Ctx.allows_push _ _ _).trans e) (Bool.and_eq_true_iff.mp h).2
    rw [OpenWf.depth e t] at l
    simp only [Fm.lift,l]

theorem liftedNat {r : Nat} (h : A.wf [0,r] = true) : A.lift .nat 0 = A :=
  frozen (c := [0,r]) (s := .nat) rfl h

theorem liftedReal {n : Nat} (h : A.wf [n,0] = true) : A.lift .real 0 = A :=
  frozen (c := [n,0]) (s := .real) rfl h

theorem growNumbers {r : Nat} (n : Nat) (h : A.wf [0,r] = true) : A.wf [n,r] = true := by
  induction n with
  | zero => exact h
  | succ n ih =>
    have w := OpenWf.lift ih .nat
    rw [liftedNat h] at w
    exact w

#print axioms frozen

end Tile

end StockSponsor.Live.WOEditor
