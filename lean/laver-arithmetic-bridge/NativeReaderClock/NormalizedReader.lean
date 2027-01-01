import NativeReaderClock.ThunkedTypes
import NativeAnnotationErasure
import GradedClocks.Internal.ApertureTierMeter
import FiniteOrderAnalysis.Internal.ApertureHeightSup
set_option autoImplicit false
namespace NativeQuery.NativeReaderClock
open Aperture.Tier Aperture.Tier.Native
open Aperture.Pure (S ValueForm Runs start liftRen)
open NativeQuery.NativeAnnotationErasure (Shape shape)

/-- Erase annotations but preserve the operational suspension at every
native type abstraction. `r` maps only original term slots; a dummy
slot inserted by a universal abstraction is never a source slot. -/
def lower : Shape → (Nat → Nat) → S
  | .var i, r => .var (r i)
  | .lam b, r => .lam (lower b (liftRen r))
  | .app f x, r => .app (lower f r) (lower x r)
  | .gen b, r => .lam (lower b (Nat.succ ∘ r))
  | .spec f, r => .app (lower f r) dummy
  | .ask f, r => .app (lower f r) thunkDraw

/-- A normalized annotation derivation, with the target proper types
and hereditary substitutions displayed. This is a separate finite
certificate input; no assertion that every raw native derivation
has already been transformed is hidden in its constructors. -/
inductive NormalizedCheck (g : Nat) : List Ty → Shape → Ty → Type where
  | var {Γ i a} : Γ[i]?=some a → NormalizedCheck g Γ (.var i) a
  | lam {Γ a b m} : NormalizedCheck g (a::Γ) m b → NormalizedCheck g Γ (.lam m) (.arr a b)
  | app {Γ f x a b} : NormalizedCheck g Γ f (.arr a b) → NormalizedCheck g Γ x a →
      NormalizedCheck g Γ (.app f x) b
  | gen {Γ j m a} : j≤g → NormalizedCheck g (Γ.map (rename (bump j))) m a →
      NormalizedCheck g Γ (.gen m) (.all j (.arr N a))
  | spec {Γ f j a} (x : Ty) : j≤g → NormalizedCheck g Γ f (.all j (.arr N a)) →
      NormalizedCheck g Γ (.spec f) (inst j 0 x a)
  | ask {Γ f a} : NormalizedCheck g Γ f (.arr thunkCN a) → NormalizedCheck g Γ (.ask f) a

/-- Actual data-valued guarded CBV derivation. The fresh thunk slot
is omitted from the source index map. -/
def NormalizedCheck.compile {g : Nat} {Γ : List Ty} {m : Shape} {a : Ty}
    (d : NormalizedCheck g Γ m a) {Δ : List Ty} {r : Nat→Nat}
    (h : Ren Γ Δ r) : CBV g Δ (lower m r) a := by
  match d with
  | .var e=>exact .var (h e)
  | .lam d=>exact .lam (d.compile h.lift)
  | .app f x=>exact .app (f.compile h) (x.compile h)
  | .gen hj d=>
    exact thunkGenTyped (d.compile (Δ:=N::Δ.map (rename (bump _))) (r:=Nat.succ ∘ r)
      (fun e=>(h.map (rename (bump _))) e))
  | .spec x hj d=>exact thunkSpecTyped hj (x:=x) (d.compile h)
  | .ask d=>exact thunkAskTyped (d.compile h)

def NormalizedCheck.root {g : Nat} {m : Shape} {a : Ty} (d : NormalizedCheck g [] m a) :
    CBV g [] (lower m id) a := d.compile (fun e=>e)

def NormalizedCheck.width {g : Nat} {m : Shape} {a : Ty} (d : NormalizedCheck g [] m a) : Nat :=
  Meter.width d.root

open Aperture.Graded Aperture.Tree Aperture

theorem normalizedWidthBound {g : Nat} {m : Shape} {a : Ty} (d : NormalizedCheck g [] m a) :
    ∃ t, Runs (start (lower m id)) t ∧ t ≼ cap g d.width true := by
  have h : guardFor (typedSeed d.root).proof ≤ d.width := Nat.le_of_eq (Meter.widthEq d.root)
  obtain ⟨_,hr,_,hle,_⟩ := budget d.root h
  exact ⟨_,hr,Tree.trans hle (fullBound _ _ false)⟩

#print axioms NormalizedCheck.compile
#print axioms normalizedWidthBound
end NativeQuery.NativeReaderClock
