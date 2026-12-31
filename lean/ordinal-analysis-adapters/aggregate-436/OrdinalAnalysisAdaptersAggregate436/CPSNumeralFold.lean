import OrdinalAnalysisAdaptersAggregate436.CPSNumeralRuntime
import OrdinalAnalysisAdaptersAggregate436.ValueEquiv
set_option autoImplicit false
namespace NativeLongAsk.OrderSemantic
open NativeLongAsk OrderCPS

def miniCont (f k : Value) : Value :=
  .closure (.app (.app (.var 1) (.var 0)) (.var 2)) [f,k]

def twoRen (e : List Value) (i j : Nat) : Nat → Nat
  | 0 => i
  | 1 => j
  | n+2 => e.length+n

theorem twoEnv {e : List Value} {f k : Value} {i j : Nat}
    (hf : e[i]?=some f) (hk : e[j]?=some k) :
    EnvMatch (twoRen e i j) [f,k] e := by
  constructor
  · intro n
    cases n with
    | zero => simp [twoRen,hf]
    | succ n =>
      cases n with
      | zero => simp [twoRen,hk]
      | succ n =>
        simp [twoRen]
  · intro n v hv
    cases n with
    | zero => simp at hv; subst v; exact ⟨f,hf,.refl _⟩
    | succ n =>
      cases n with
      | zero => simp at hv; subst v; exact ⟨k,hk,.refl _⟩
      | succ n => simp at hv

theorem miniFoldEquiv (R : Ty) (n : Nat) (x h f k₀ nu k : Value) (e : List Value) :
    ValueEquiv (miniCont f k) (foldContinuation R (x::h::f::k₀::nu::e) n k) := by
  apply ValueEquiv.forward
  let E := k::foldValue R (x::h::f::k₀::nu::e) n::x::h::f::k₀::nu::e
  have he : EnvMatch (twoRen E 4 0) [f,k] E := twoEnv rfl rfl
  exact he.closure (.app (.app (.var _) (.var _)) (.var _))

theorem foldZeroInv {R : Ty} {x : Value} {e : List Value} {k r : Value}
    (h : Apply (foldValue R (x::e) 0) k r) : Apply k x r := by
  cases h with
  | closure hb =>
    cases hb with
    | app hf ha hr =>
      have ef := Run.unique hf (.var rfl)
      have ea := Run.unique ha (.var rfl)
      subst_vars
      exact hr

theorem foldSuccInv {R : Ty} {e : List Value} {n : Nat} {k r : Value}
    (h : Apply (foldValue R e (n+1)) k r) :
    Apply (foldValue R e n) (foldContinuation R e n k) r := by
  cases h with
  | closure hb =>
    cases hb with
    | app hf ha hr =>
      have ef := Run.unique hf (.var rfl)
      have ea := Run.unique ha (.lam _ _ _)
      subst_vars
      exact hr

/-- Independent finite operational characterization of the CPS
numeral's iteration. Each successor changes only the continuation. -/
inductive IterApplies (f x : Value) : Nat → Value → Value → Prop where
  | zero {k r} : Apply k x r → IterApplies f x 0 k r
  | succ {n k r} : IterApplies f x n (miniCont f k) r → IterApplies f x (n+1) k r

theorem foldIterationForward {R : Ty} {x h f k₀ nu : Value} {e : List Value}
    {n : Nat} {k r : Value} (hi : IterApplies f x n k r) :
    ∃ s, Apply (foldValue R (x::h::f::k₀::nu::e) n) k s ∧ ValueEquiv r s := by
  induction hi with
  | zero hr => exact ⟨_,foldZeroApply hr,.refl _⟩
  | @succ n k r hi ih =>
    obtain ⟨s,hs,rs⟩ := ih
    obtain ⟨u,hu,su⟩ := Apply.argumentEquiv (miniFoldEquiv R n x h f k₀ nu k e) hs
    exact ⟨u,foldSuccessorApply hu,.trans rs su⟩

theorem foldIterationBackward {R : Ty} {x h f k₀ nu : Value} {e : List Value}
    {n : Nat} {k r : Value}
    (hf : Apply (foldValue R (x::h::f::k₀::nu::e) n) k r) :
    ∃ s, IterApplies f x n k s ∧ ValueEquiv r s := by
  induction n generalizing k r with
  | zero => exact ⟨r,.zero (foldZeroInv hf),.refl _⟩
  | succ n ih =>
    obtain ⟨u,hu,ru⟩ := Apply.argumentEquiv (miniFoldEquiv R n x h f k₀ nu k e).symm (foldSuccInv hf)
    obtain ⟨z,hz,uz⟩ := ih hu
    exact ⟨z,.succ hz,.trans ru uz⟩

#print axioms foldIterationForward
#print axioms foldIterationBackward
end NativeLongAsk.OrderSemantic