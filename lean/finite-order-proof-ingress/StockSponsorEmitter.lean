import SourceProofTransport.Sponsor.StockSponsorLaunch
import StockLazyUnifiedRigidReceive
import StockLazyUnifiedRigidQuiet

/-!
**Search terms** · polymorphic price erasure | actual E program |
closure layout | left-to-right capture | alias | scope |
no oracle | quiet compilation

The domain of the compiler is the open syntax. Neither a closed bill,
its interpretation nor a live proof configuration is an input. Function
calls, pairs and closures use existing E instructions.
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


/-- The total slot map uses a fixed zero for unused slots.
All proof-side indices remain in source order. -/
structure Layout where
  slot : Nat → Nat
  pad : Nat

def blank : Layout := ⟨fun _ => 0,0⟩

def Layout.more (s : Layout) : Layout :=
  ⟨put 0 (fun i => s.slot i + 1),s.pad + 1⟩

def Layout.skip (s : Layout) : Layout :=
  ⟨fun i => s.slot i + 1,s.pad + 1⟩

def Layout.one (s : Layout) : Layout :=
  ⟨put 0 (fun _ => s.pad + 1),s.pad + 1⟩

def Layout.two (s : Layout) : Layout :=
  ⟨put 1 (put 0 (fun _ => s.pad + 2)),s.pad + 2⟩

def Layout.openPair (s : Layout) : Layout :=
  ⟨put 1 (put 0 (fun i => s.slot (i+1) + 2)),s.pad + 2⟩

def Layout.route (s : Layout) (is : List Nat) : Layout :=
  ⟨fun i => (is[i]?.map s.slot).getD s.pad,s.pad⟩

mutual
def value (s : Layout) : Arg → E
  | .slot i => .ret (s.slot i)
  | .unit => .zero
  | .pair x y => .bind (value s x) (.bind (value s.skip y) (.lam (pairBody 1 0)))
  | .fn p => .lam (emit s.more p)
  | .one p x => .bind (value s x) (.lam (emit s.one.more p))
  | .two p x y => .bind (value s x) (.bind (value s.skip y) (.lam (emit s.two.more p)))
def emit (s : Layout) : Plan → E
  | .stop => .zero
  | .reserve p => emit s p
  | .both r p q => if r then emit s q else emit s p
  | .use f x => .bind (value s f) (.bind (value s.skip x) (.call 1 0))
  | .push x p => .bind (value s x) (emit s.more p)
  | .route is p => emit (s.route is) p
  | .split p => openBoth (s.slot 0) (emit s.openPair p)
end

mutual
theorem quietValue (s : Layout) (x : Arg) : QuietCode (value s x) := by
  cases x with
  | slot _ => exact .ret _
  | unit => exact .zero
  | pair x y =>
    exact .bind (quietValue s x) (.bind (quietValue s.skip y) (.lam (.bind (.call _ _) (.call _ _))))
  | fn p => exact .lam (quietPlan s.more p)
  | one p x => exact .bind (quietValue s x) (.lam (quietPlan s.one.more p))
  | two p x y =>
    exact .bind (quietValue s x) (.bind (quietValue s.skip y) (.lam (quietPlan s.two.more p)))
termination_by structural x

theorem quietPlan (s : Layout) (p : Plan) : QuietCode (emit s p) := by
  cases p with
  | stop => exact .zero
  | reserve p => exact quietPlan s p
  | both r p q => cases r; exact quietPlan s p; exact quietPlan s q
  | use f x => exact .bind (quietValue s f) (.bind (quietValue s.skip x) (.call _ _))
  | push x p => exact .bind (quietValue s x) (quietPlan s.more p)
  | route is p => exact quietPlan (s.route is) p
  | split p => exact .bind (.lam (.lam (quietPlan s.openPair p))) (.call _ _)
termination_by structural p
end

/-- Exact code and incoming capture in the physical closure. -/
inductive Carries : V → Data → Prop where
  | unit : Carries .unit (.num 0)
  | pair {x y : V} {ρ : Env} : Carries x (ρ 1) → Carries y (ρ 0) →
      Carries (.pair x y) (.clos (pairBody 1 0) ρ)
  | fn {p : Plan} {g : Store} {ρ : Env} (s : Layout) :
      ρ s.pad = .num 0 → (∀ i, Carries (get g i) (ρ (s.slot i))) →
      Carries (.fn p g) (.clos (emit s.more p) ρ)

structure FitsAt (s : Layout) (g : Store) (ρ : Env) : Prop where
  pad : ρ s.pad = .num 0
  slots : ∀ i, Carries (get g i) (ρ (s.slot i))

variable {s : Layout} {g : Store} {ρ : Env} {u v : V} {x y : Data}

theorem base (ρ : Env) : FitsAt blank [] (put (.num 0) ρ) := by
  refine ⟨rfl,fun i => ?_⟩
  have e : get [] i = .unit := by simp [get]
  rw [e]
  exact .unit

theorem FitsAt.more (w : FitsAt s g ρ) (h : Carries u x) :
    FitsAt s.more (u::g) (put x ρ) := by
  refine ⟨w.pad,fun i => ?_⟩
  cases i with
  | zero => exact h
  | succ i => exact w.slots i

theorem FitsAt.skip (w : FitsAt s g ρ) (x : Data) :
    FitsAt s.skip g (put x ρ) := ⟨w.pad,w.slots⟩

theorem FitsAt.one (w : FitsAt s g ρ) (h : Carries u x) :
    FitsAt s.one [u] (put x ρ) := by
  refine ⟨w.pad,fun i => ?_⟩
  cases i with
  | zero => exact h
  | succ i =>
    change Carries (get [] i) (ρ s.pad)
    rw [w.pad]
    simp only [get,List.getElem?_nil,Option.getD_none]
    exact .unit

theorem FitsAt.two (w : FitsAt s g ρ) (a : Carries u x) (b : Carries v y) :
    FitsAt s.two [u,v] (put y (put x ρ)) := by
  refine ⟨w.pad,fun i => ?_⟩
  rcases i with _|_|i
  · exact a
  · exact b
  · change Carries (get [] i) (ρ s.pad)
    rw [w.pad]
    simp only [get,List.getElem?_nil,Option.getD_none]
    exact .unit

theorem FitsAt.openPair (w : FitsAt s (.pair u v :: g) ρ)
    (a : Carries u x) (b : Carries v y) :
    FitsAt s.openPair (u::v::g) (put y (put x ρ)) := by
  refine ⟨w.pad,fun i => ?_⟩
  rcases i with _|_|i
  · exact a
  · exact b
  · exact w.slots (i+1)

theorem FitsAt.route (w : FitsAt s g ρ) (is : List Nat) :
    FitsAt (s.route is) (is.map (get g)) ρ := by
  refine ⟨w.pad,fun i => ?_⟩
  dsimp only [Layout.route,get]
  rw [List.getElem?_map]
  cases e : is[i]? with
  | none => change Carries .unit (ρ s.pad); rw [w.pad]; exact .unit
  | some j => exact w.slots j

#print axioms quietPlan
#print axioms FitsAt.openPair

end StockSponsor.Erase
