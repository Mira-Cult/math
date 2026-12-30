import StockSponsorEmitter

/-!
**Search terms** · exact E value construction | syntax-only local ticks |
Church pair | capture positions | no program evaluation | closure
-/

set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.Erase
open Aperture.Pure renaming extend → put
open Aperture.Pure.Oracle (E Data Env Job)
open Aperture.Descent (Stream)
open Aperture.Tier.RigidLazyCompiler (FocusSpan QuietCode)
open Aperture.Tier.GentzenTypedECompositional.OnlineQuote (Actual)
open Aperture.Tier.Source.AndIntro (pairBody openBoth)

open Aperture.Tier.GentzenTypedECompositional.OnlineQuote renaming Mark → Tick

def Ticks (n : Nat) (m : E) (ρ : Env) (x : Data) : Prop :=
  ∀ stream, Actual stream (.run m ρ) x (List.replicate n .tick)

theorem Ticks.bind {m b : E} {ρ : Env} {x y : Data} {n h : Nat}
    (a : Ticks n m ρ x) (c : Ticks h b (put x ρ) y) : Ticks (n+h+1) (.bind m b) ρ y := by
  intro stream
  rw [List.replicate_succ,←List.replicate_append_replicate]
  exact .bind (a stream) (c stream)

theorem lambda (p : E) (ρ : Env) : Ticks 1 (.lam p) ρ (.clos p ρ) := fun _ => .lam

/-- A local syntactic amount. Nothing under a lambda is counted. -/
def ticks : Arg → Nat
  | .slot _ | .unit | .fn _ => 1
  | .one _ x => ticks x + 1 + 1
  | .pair x y | .two _ x y => ticks x + (ticks y + 1 + 1) + 1

/-- Physical E values without evaluating an application. This is the
ordinary left-to-right evaluation of the argument grammar alone. -/
def data (s : Layout) (ρ : Env) : Arg → Data
  | .slot i => ρ (s.slot i)
  | .unit => .num 0
  | .pair x y =>
    let τ := put (data s ρ x) ρ
    .clos (pairBody 1 0) (put (data s.skip τ y) τ)
  | .fn p => .clos (emit s.more p) ρ
  | .one p x => .clos (emit s.one.more p) (put (data s ρ x) ρ)
  | .two p x y =>
    let τ := put (data s ρ x) ρ
    .clos (emit s.two.more p) (put (data s.skip τ y) τ)

theorem delivered (s : Layout) (ρ : Env) (x : Arg) :
    Ticks (ticks x) (value s x) ρ (data s ρ x) := by
  cases x with
  | slot => exact fun _ => .ret
  | unit => exact fun _ => .zero
  | fn => exact fun _ => .lam
  | one _ x => exact (delivered s ρ x).bind (lambda _ _)
  | pair x y | two _ x y =>
    exact (delivered s ρ x).bind ((delivered s.skip (put (data s ρ x) ρ) y).bind (lambda _ _))
termination_by structural x

theorem represents {s : Layout} {ρ : Env} {g : Store} (w : FitsAt s g ρ) (x : Arg) :
    Carries (x.fill g) (data s ρ x) := by
  cases x with
  | slot i => exact w.slots i
  | unit => exact .unit
  | pair x y => exact .pair (represents w x) (represents (w.skip (data s ρ x)) y)
  | fn => exact .fn s w.pad w.slots
  | one _ x =>
    have t := w.one (represents w x)
    exact .fn s.one t.pad t.slots
  | two _ x y =>
    have t := w.two (represents w x) (represents (w.skip (data s ρ x)) y)
    exact .fn s.two t.pad t.slots
termination_by structural x

/-- Reach precisely the receiver and operand of a real call. -/
theorem enterCall (s : Layout) (ρ : Env) (f x : Arg) :
    FocusSpan (1+ticks x+1+ticks f+1) (.run (emit s (.use f x)) ρ)
      (.invoke (data s ρ f) (data s.skip (put (data s ρ f) ρ) x)) :=
  .bind (delivered s ρ f) (.bind (delivered s.skip _ x) (.call (.empty _)))

#print axioms delivered
#print axioms represents
#print axioms enterCall

end StockSponsor.Erase
