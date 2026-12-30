import GradedClocks.Internal.ApertureSimulation
import FiniteOrderCollapsing.Structural.StructuralMajorant
/-! Exact source-tree bisimulation under trimming of captured environments.
This bounds a lambda descriptor's arity by the free-variable width of its
static source body, independently of the actual numerical replies or the
higher-order types at which it is instantiated. -/
namespace FiniteTrace.CaptureBisimulation
open Aperture.Pure

def width : S → Nat
  | .var i => i+1
  | .lam m => width m - 1
  | .app f a => max (width f) (width a)
  | .draw => 0

inductive VRel : Value → Value → Prop where
  | free (i : Nat) : VRel (.free i) (.free i)
  | num (n : Nat) : VRel (.num n) (.num n)
  | iter {n f g} : VRel f g → VRel (.iter n f) (.iter n g)
  | clos {m ρ σ} : (∀ i, i < width m-1 → VRel (ρ i) (σ i)) → VRel (.clos m ρ) (.clos m σ)

def ERel (n : Nat) (ρ σ : Locals) := ∀ i, i<n → VRel (ρ i) (σ i)

theorem ERel.restrict {m n ρ σ} (h : ERel n ρ σ) (hm : m ≤ n) : ERel m ρ σ :=
  fun i hi => h i (by omega)

theorem ERel.extend {n ρ σ a b} (h : ERel (n-1) ρ σ) (e : VRel a b) : ERel n (extend a ρ) (extend b σ) := by
  intro i hi
  cases i with
  | zero => exact e
  | succ i => exact h i (by omega)

inductive KRel : Stack → Stack → Prop where
  | done : KRel .done .done
  | arg {a ρ σ k l} : ERel (width a) ρ σ → KRel k l → KRel (.arg a ρ k) (.arg a σ l)
  | fn {f g k l} : VRel f g → KRel k l → KRel (.fn f k) (.fn g l)
  | more {n f g k l} : VRel f g → KRel k l → KRel (.more n f k) (.more n g l)

inductive CRel : Config → Config → Prop where
  | eval {m ρ σ k l} : ERel (width m) ρ σ → KRel k l → CRel (.eval m ρ k) (.eval m σ l)
  | ret {a b k l} : VRel a b → KRel k l → CRel (.ret a k) (.ret b l)
  | call {f g a b k l} : VRel f g → VRel a b → KRel k l → CRel (.call f a k) (.call g b l)


end FiniteTrace.CaptureBisimulation
