import OrdinalAnalysisAdaptersAggregate436.CPSNumeralFold
import OrderCPSShape
set_option autoImplicit false
namespace NativeLongAsk.OrderSemantic
open NativeLongAsk NativeQuery.NativeAnnotationErasure OrderCPS

/-- Actual compiler computation on the Church iterator body. No
input primitive is used by this particular source expression. -/
def iterateComp (R : Ty) : Nat → Term
  | 0 => returnValue R (.var 0) (.var 0)
  | n+1 => applyComp R (.var 0) (.var 0)
      (returnValue R (.arr (.var 0) (C R (.var 0))) (.var 1)) (iterateComp R n)

def iterateCompValue (R : Ty) (n : Nat) (e : List Value) : Value :=
  match iterateComp R n with
  | .lam _ b => .closure b e
  | _ => .zero

theorem iterateCompEval (R : Ty) (n : Nat) (e : List Value) :
    Eval (iterateComp R n) e (iterateCompValue R n e) := by
  cases n <;> exact .lam _ _ _

theorem iterateCompShape (R : Ty) (o p s n : Nat) :
    shape (iterateComp R n)=compileShape o p s (shape (iterateBody n)) := by
  induction n with
  | zero => exact returnShape _ _ _
  | succ n ih =>
    change shape (applyComp R (.var 0) (.var 0) (returnValue R (.arr (.var 0) (C R (.var 0))) (.var 1)) (iterateComp R n)) = compileShape o p s (shape (.app (.var 1) (iterateBody n)))
    rw [applyShape,returnShape,ih]
    rfl

def iterateCont (f k : Value) (e : List Value) : Value :=
  .closure (.app (.app (.var 1) (.var 0)) (.var 2)) (f::k::e)

theorem miniIterateEquiv (f k : Value) (e : List Value) :
    ValueEquiv (miniCont f k) (iterateCont f k e) :=
  .forward ((twoEnv (e:=f::k::e) (i:=0) (j:=1) rfl rfl).closure
    (.app (.app (.var _) (.var _)) (.var _)))

theorem iterateZeroRun {R : Ty} {x f k r : Value} {e : List Value}
    (h : Apply k x r) : Apply (iterateCompValue R 0 (x::f::e)) k r :=
  .closure (.app (.var rfl) (.var rfl) h)

theorem iterateZeroInv {R : Ty} {x f k r : Value} {e : List Value}
    (h : Apply (iterateCompValue R 0 (x::f::e)) k r) : Apply k x r := by
  cases h with
  | closure h =>
    cases h with
    | app h₁ h₂ hr =>
      have e₁ := Run.unique h₁ (.var rfl)
      have e₂ := Run.unique h₂ (.var rfl)
      subst_vars
      exact hr

theorem iterateSuccRun {R : Ty} {x f k p r : Value} {e : List Value} {n : Nat}
    (hp : Eval ((iterateComp R n).ren (·+2)) (f::k::x::f::e) p)
    (hr : Apply p (iterateCont f k (x::f::e)) r) :
    Apply (iterateCompValue R (n+1) (x::f::e)) k r :=
  .closure (.app (.lam _ _ _) (.lam _ _ _)
    (.closure (.app (.var rfl) (.var rfl)
      (.closure (.app hp (.lam _ _ _) hr)))))

theorem iterateSuccInv {R : Ty} {x f k r : Value} {e : List Value} {n : Nat}
    (h : Apply (iterateCompValue R (n+1) (x::f::e)) k r) :
    ∃ p, Eval ((iterateComp R n).ren (·+2)) (f::k::x::f::e) p ∧
      Apply p (iterateCont f k (x::f::e)) r := by
  cases h with
  | closure h =>
    cases h with
    | app hf hk hret =>
      have ef := Run.unique hf (.lam _ _ _)
      have ek := Run.unique hk (.lam _ _ _)
      subst_vars
      cases hret with
      | closure hret =>
        cases hret with
        | app hk' hf' hnext =>
          have ek := Run.unique hk' (.var rfl)
          have ef := Run.unique hf' (.var rfl)
          subst_vars
          cases hnext with
          | closure hnext =>
            cases hnext with
            | app hp hq hr =>
              have eq := Run.unique hq (.lam _ _ _)
              subst_vars
              exact ⟨_,hp,hr⟩

theorem iterateCompForward {R : Ty} {x f k r : Value} {e : List Value} {n : Nat}
    (hi : IterApplies f x n k r) :
    ∃ s, Apply (iterateCompValue R n (x::f::e)) k s ∧ ValueEquiv r s := by
  induction hi with
  | zero h => exact ⟨_,iterateZeroRun h,.refl _⟩
  | @succ n k r h ih =>
    obtain ⟨s,hs,rs⟩ := ih
    obtain ⟨u,hu,su⟩ := Apply.argumentEquiv (miniIterateEquiv f k (x::f::e)) hs
    obtain ⟨p,hp,rp⟩ := evalAfterPrefix (iterateCompEval R n (x::f::e)) [f,k]
    obtain ⟨z,hz,uz⟩ := Apply.functionEquiv (.forward rp) hu
    exact ⟨z,iterateSuccRun hp hz,.trans rs (.trans su uz)⟩

theorem iterateCompBackward {R : Ty} {x f k r : Value} {e : List Value} {n : Nat}
    (hi : Apply (iterateCompValue R n (x::f::e)) k r) :
    ∃ s, IterApplies f x n k s ∧ ValueEquiv r s := by
  induction n generalizing k r with
  | zero => exact ⟨_,.zero (iterateZeroInv hi),.refl _⟩
  | succ n ih =>
    obtain ⟨p,hp,hr⟩ := iterateSuccInv hi
    obtain ⟨q,hq,rq⟩ := evalAfterPrefix (iterateCompEval R n (x::f::e)) [f,k]
    have eq := Run.unique hp hq
    subst p
    obtain ⟨u,hu,ru⟩ := Apply.functionEquiv (.backward rq) hr
    obtain ⟨z,hz,uz⟩ := Apply.argumentEquiv (miniIterateEquiv f k (x::f::e)).symm hu
    obtain ⟨s,hs,zs⟩ := ih hz
    exact ⟨s,.succ hs,.trans ru (.trans uz zs)⟩

theorem dynamicNumeralMatchesIterator {R R' : Ty} {x h f k₀ nu k r : Value} {e e' : List Value} {n : Nat}
    (hr : Apply (foldValue R (x::h::f::k₀::nu::e) n) k r) :
    ∃ s, Apply (iterateCompValue R' n (x::f::e')) k s ∧ ValueEquiv r s := by
  obtain ⟨u,hu,ru⟩ := foldIterationBackward hr
  obtain ⟨s,hs,us⟩ := iterateCompForward hu
  exact ⟨s,hs,.trans ru us⟩

theorem iteratorMatchesDynamicNumeral {R R' : Ty} {x h f k₀ nu k r : Value} {e e' : List Value} {n : Nat}
    (hr : Apply (iterateCompValue R' n (x::f::e')) k r) :
    ∃ s, Apply (foldValue R (x::h::f::k₀::nu::e) n) k s ∧ ValueEquiv r s := by
  obtain ⟨u,hu,ru⟩ := iterateCompBackward hr
  obtain ⟨s,hs,us⟩ := foldIterationForward hu
  exact ⟨s,hs,.trans ru us⟩

#print axioms dynamicNumeralMatchesIterator
#print axioms iteratorMatchesDynamicNumeral
end NativeLongAsk.OrderSemantic