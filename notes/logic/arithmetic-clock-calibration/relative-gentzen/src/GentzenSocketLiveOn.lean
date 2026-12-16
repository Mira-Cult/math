import GentzenSocketCheckedRun

/-! The same operational observation is available after each metered prefix. The stream quantifier is outside the existence of any first failure or its delivery run. -/
namespace Gentzen.Reducer.Mix.Meter
open Z3Source
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 1200000
set_option pp.proofs false

open Aperture Aperture.Graded Aperture.Graded.Raw Aperture.Tier.Source
open Gentzen.Socket.Raw (Room)
open Gentzen.Reducer.Payment
variable {k n m j : Nat} {i : Target.Input k}
variable {r s t : Payment.Slot i} {xs ys zs : List Event}

open Gentzen.Reducer.Mix.Output (Stamp push exec emit lines)
variable {program : Body (Payment.band i) (Payment.width i)}
  {A B C : List Pf} {as bs : List Stamp}

def LiveOn (i : Target.Input k) (program : Body (Payment.band i) (Payment.width i))
    (n j : Nat) (r : Payment.Slot i) (xs : List Event) : Prop :=
  Cursor i program n j r xs ∧
  ∀ g : Descent.Stream,
    ∃ m x es ys, Failure.Bad (Bridge.test i.code) g m ∧
      (∀ {p : Pf} (e : infer (Ctx.empty k) p = some (Payment.Claim i)),
        Descent.reads (Target.tree (Payment.recode i e) false) g = m+2) ∧
      Graded.Trace (rules program) sourceLabel r es (.run x []) ∧
      Graded.Trace (Graded.clock (Payment.tier i) (Payment.width i)) clockLabel
        (project r) ys (.run (erase x) []) ∧
      Graded.Trace (Graded.clock (Payment.tier i) (Payment.width i)) clockLabel
        Graded.start (xs++ys) (.run (erase x) []) ∧
      Delivered (Payment.width i) (erase x) ∧ ys.map Event.external = es ∧
      ys.flatMap Event.answers = prefixOf (m+2) g ∧
      (xs++ys).flatMap Event.answers = prefixOf (m+2) g

theorem Cursor.live (u : Cursor i program n j r xs) : LiveOn i program n j r xs :=
  ⟨u,fun g => u.resume g⟩

def Internal (i : Target.Input k) (program : Body (Payment.band i) (Payment.width i))
    (n : Nat) (w : Bill) (xs : List Event) (r : Payment.Slot i) : Prop :=
  Paid i program n n Graded.start [] w.word xs r ∧ xs.length = w.charge ∧
  ∀ (a b : List Action), w.word = a ++ b →
    ∃ u vs ws, xs = vs++ws ∧ Paid i program n n Graded.start [] a vs u ∧
      LiveOn i program n (n-cost a) u vs ∧ Paid i program n (n-cost a) u vs b ws r

def External (i : Target.Input k) (program : Body (Payment.band i) (Payment.width i))
    (n j : Nat) (r : Payment.Slot i) (xs : List Event)
    (out : Pf) (ys : List Event) (s : Payment.Slot i) : Prop :=
  Assembly i program n j r xs (emit out) [] [out] ys s ∧ ys.length = lines out ∧
  ∀ (a b : List Stamp), emit out = a ++ b →
    ∃ B u vs ws, ys = vs++ws ∧ Output.Stack k B ∧
      Assembly i program n j r xs a [] B vs u ∧
      LiveOn i program n (j-a.length) u (xs++vs) ∧
      Assembly i program n (j-a.length) u (xs++vs) b B [out] ws s

def Settlement (i : Target.Input k) (program : Body (Payment.band i) (Payment.width i))
    (n : Nat) (out : Pf) (w : Bill) : Prop :=
  infer (Ctx.empty k) out = some (Payment.Claim i) ∧ Relative out ∧
    w.charge + lines out ≤ n ∧ LiveOn i program n n Graded.start [] ∧
    ∃ r s xs ys, Internal i program n w xs r ∧
      External i program n (n-w.charge) r xs out ys s ∧
      LiveOn i program n (n-w.charge-lines out) s (xs++ys)

end Gentzen.Reducer.Mix.Meter

#print axioms Gentzen.Reducer.Mix.Meter.Cursor.live
