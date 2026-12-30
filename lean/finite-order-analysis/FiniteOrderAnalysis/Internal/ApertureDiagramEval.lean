import FiniteOrderAnalysis.Internal.ApertureDiagramQuotient

/-! Primitive-recursion equations on the quotient, for diagram
values with arbitrary parameters. -/
namespace Aperture.Names.Mixed.Numerics
open Z3Source Z3Source.Diagram Bridge Formula
noncomputable section
variable {B : Base} {m n : Nat}

def addArg (x : Q B) (xs : Args B n) : Args B (n+1) := Fin.cases x xs

@[simp] theorem argZero (x : Q B) (xs : Args B n) : addArg x xs 0 = x := rfl
@[simp] theorem argNext (x : Q B) (xs : Args B n) (i : Fin n) :
    addArg x xs i.succ = xs i := rfl

theorem liftArgs (x : NumTm) (xs : Terms n) :
    lit B ∘ terms x xs = addArg (lit B x) (lit B ∘ xs) := by
  funext i
  cases i using Fin.cases <;> rfl

theorem lowerArgs (x : Q B) (xs : Args B n) :
    raw ∘ addArg x xs = terms (raw x) (raw ∘ xs) := by
  funext i
  cases i using Fin.cases <;> rfl

theorem roundArgs (xs : Args B n) : lit B ∘ (raw ∘ xs) = xs := by
  funext i; exact lit_raw _

theorem evBase (p : PR n) (f : PR (n+2)) (xs : Args B n) :
    eval B (.recN p f) (addArg 0 xs) = eval B p xs := by
  have h := correct.mp (Rec.start (f := f) B.enough (evaluates p xs))
  rw [liftArgs,lit_zero,roundArgs,lit_raw] at h
  exact h

theorem evStep (p : PR n) (f : PR (n+2)) (x : Q B) (xs : Args B n) :
    eval B (.recN p f) (addArg (S x) xs) =
      eval B f (addArg (eval B (.recN p f) (addArg x xs)) (addArg x xs)) := by
  have a := evaluates (.recN p f) (addArg x xs)
  have b := evaluates f (addArg (eval B (.recN p f) (addArg x xs)) (addArg x xs))
  rw [lowerArgs] at a
  rw [lowerArgs,lowerArgs] at b
  have z := correct.mp (Rec.advance B.enough a b)
  rw [liftArgs,lit_next,lit_raw,roundArgs,lit_raw] at z
  exact z

def one (p : PR 1) (x : Q B) := eval B p (addArg x Fin.elim0)
def two (p : PR 2) (x y : Q B) := eval B p (addArg x (addArg y Fin.elim0))

theorem evOne (p : PR 1) (u : PR n) (xs : Args B n) :
    eval B (Code.one p u) xs = one p (eval B u xs) := by
  rw [Code.one,evComp,one]
  congr 1; funext i; cases i using Fin.cases with
  | zero => rfl
  | succ i => exact Fin.elim0 i

theorem evTwo (p : PR 2) (u v : PR n) (xs : Args B n) :
    eval B (Code.two p u v) xs = two p (eval B u xs) (eval B v xs) := by
  rw [Code.two,evComp,two]
  congr 1; funext i; cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    cases i using Fin.cases with
    | zero => rfl
    | succ j => exact Fin.elim0 j

theorem evInc (u : PR n) (xs : Args B n) :
    eval B (Code.inc u) xs = S (eval B u xs) := by
  rw [Code.inc,evOne,one,evSucc]; rfl

def numeral (B : Base) : Nat → Q B
  | 0 => 0
  | j+1 => S (numeral B j)

theorem evConst (j : Nat) (xs : Args B n) :
    eval B (Code.constant j) xs = numeral B j := by
  induction j with
  | zero => exact evZero _
  | succ n ih => rw [Code.constant,evInc,ih,numeral]

theorem evProj1 (i : Fin 1) (x : Q B) : one (.proj i) x = x := by
  rw [one,evProj]
  cases i using Fin.cases with
  | zero => rfl
  | succ i => exact Fin.elim0 i

end
end Aperture.Names.Mixed.Numerics

