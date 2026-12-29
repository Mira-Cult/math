import GradedClocks.Internal.ApertureBridge
import GradedClocks.Internal.AperturePrimitive
import GradedClocks.Internal.ApertureBatch
import GradedClocks.Internal.AperturePointers
import GradedClocks.Internal.AperturePR
import GradedClocks.Internal.ApertureWord
import GradedClocks.Internal.ApertureKBAdapter
import GradedClocks.Internal.ApertureKB
import GradedClocks.Internal.ApertureAddressed
import GradedClocks.Internal.ApertureHistoryAdapter
import GradedClocks.Internal.ApertureHistory
import GradedClocks.Internal.ApertureSupremum
import GradedClocks.Internal.ApertureFormula


/-!
**Search terms** · invert the printed PR graph formula of an arbitrary arity,
recover the variable slots through de Bruijn shifts and primitive
recursion, deterministic syntax traversal without enumeration.
-/
namespace StockSponsor.Live.WOEditor
open Z3Source Aperture
open Aperture.Bridge (PR test)

namespace Decode
open Formula (shift exVec conjunction terms)
variable {n : Nat}

abbrev Slots (n : Nat) := Fin n → Nat
def vars (s : Slots n) : Formula.Terms n := fun j => .var (s j)
def Distinct (s : Slots n) := ∀ i j, s i = s j → i = j

def find : (n : Nat) → Slots n → Nat → Option (Fin n)
  | 0, _, _ => none
  | n+1, s, j =>
    if s 0 = j then some 0
    else (find n (fun i => s i.succ) j).map Fin.succ

theorem tail {s : Slots (n+1)} (h : Distinct s) : Distinct (fun i : Fin n => s i.succ) :=
  fun _ _ e => Fin.succ_inj.mp (h _ _ e)

theorem found {s : Slots n} (h : Distinct s) (j : Fin n) : find n s (s j) = some j := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    cases j using Fin.cases with
    | zero => rw [find,ite_eq_left rfl]
    | succ i =>
      have a : s 0 ≠ s i.succ := fun e => Fin.succ_ne_zero i (h _ _ e).symm
      rw [find,ite_eq_right a,ih (tail h) i]
      rfl

def bump (m : Nat) (s : Slots n) : Slots n := fun i => s i + m
def head (n : Nat) : Slots n := fun i => i.val
def base (s : Slots (n+1)) : Slots n := fun j => s j.succ+1
def step (s : Slots (n+1)) : Slots (n+2) :=
  Fin.cases 1 (Fin.cases 2 fun j => s j.succ+3)

theorem bumpOK (m : Nat) {s : Slots n} (h : Distinct s) : Distinct (bump m s) :=
  fun _ _ e => h _ _ (Nat.add_right_cancel e)

theorem headOK (n : Nat) : Distinct (head n) := fun _ _ e => Fin.ext e

theorem baseOK {s : Slots (n+1)} (h : Distinct s) : Distinct (base s) :=
  bumpOK 1 (tail h)

theorem stepOK {s : Slots (n+1)} (h : Distinct s) : Distinct (step s) := by
  intro i j
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => exact fun _ => rfl
    | succ j => cases j using Fin.cases <;> simp only [step,Fin.cases_zero,Fin.cases_succ] <;> first | trivial | omega
  | succ i =>
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => simp only [step,Fin.cases_zero,Fin.cases_succ] <;> omega
      | succ j => cases j using Fin.cases <;> simp only [step,Fin.cases_zero,Fin.cases_succ] <;> first | trivial | omega
    | succ i =>
      cases j using Fin.cases with
      | zero => simp only [step,Fin.cases_zero,Fin.cases_succ] <;> omega
      | succ j =>
        cases j using Fin.cases with
        | zero => simp only [step,Fin.cases_zero,Fin.cases_succ] <;> omega
        | succ j =>
          intro e
          have v := bumpOK 3 (tail h) i j e
          rw [v]

theorem shiftVar (m z : Nat) : shift m (.var z) = .var (z+m) := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [shift,ih,NumTm.lift,Nat.zero_le,↓reduceIte,Nat.add_assoc]

theorem bumpVars (m : Nat) (s : Slots n) :
    (fun j => shift m (vars s j)) = vars (bump m s) :=
  funext fun _ => shiftVar _ _

theorem baseVars (s : Slots (n+1)) :
    (fun j : Fin n => shift 1 (vars s j.succ)) = vars (base s) :=
  funext fun _ => shiftVar _ _

theorem stepVars (s : Slots (n+1)) :
    terms (.var 1) (terms (.var 2) (fun j : Fin n => shift 3 (vars s j.succ))) =
      vars (step s) := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => cases i using Fin.cases with
    | zero => rfl
    | succ j => exact shiftVar _ _

def peel : Fm → Nat × Fm
  | .ex .nat a => ((peel a).1+1,(peel a).2)
  | a => (0,a)

theorem peeled (m : Nat) (a : Fm) :
    peel (exVec m a) = ((peel a).1 + m,(peel a).2) := by
  induction m generalizing a with
  | zero => rfl
  | succ m ih =>
    rw [exVec,ih,peel]
    exact congrArg (fun v => (v,(peel a).2)) (by omega)

def parts : Fm → Fm × Fm
  | .and a b => (a,b)
  | _ => (.bot,.bot)

def args : (m : Nat) → Fm → (Fin m → Fm)
  | 0, _ => Fin.elim0
  | m+1, a => Fin.cases (parts a).1 (args m (parts a).2)

theorem bundled (m : Nat) (f : Fin m → Fm) : args m (conjunction m f) = f := by
  induction m with
  | zero => funext j; exact Fin.elim0 j
  | succ m ih =>
    funext j
    cases j using Fin.cases with
    | zero => rfl
    | succ i => exact congrFun (ih (fun j => f j.succ)) i

end Decode

end StockSponsor.Live.WOEditor
