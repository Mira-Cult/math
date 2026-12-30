
import StockLazyUnifiedRigidPairIngress

set_option warningAsError true

namespace Aperture.Tier.RigidLazyCompiler
open RichGentzen.Signed StockIndexedCutTree
open Aperture.Pure (extend)
open Aperture.Pure.Oracle (Data)
open Aperture.Tier.GentzenTypedECompositional.OnlineQuote.Higher (Route)
open StockLazyUnifiedCell (Cell)
open StockLazyUnifiedFront (Code)
open StockIndexedCutTree.AndGate (readParent readParent_index parentIndex read_ext)

def routeAfter {G H I : List Ty} (f : Route G H) (g : Route H I) : Route G I :=
  ⟨g.slot ∘ f.slot,fun h => g.valid (f.valid h)⟩

theorem routeAfter_push {G H I : List Ty} (f : Route G H) (g : Route H I) (a : Ty) :
    routeAfter (f.push a) (g.push a) = (routeAfter f g).push a := by
  cases f
  cases g
  unfold routeAfter Aperture.Tier.GentzenTypedECompositional.OnlineQuote.Higher.Route.push
  congr 1
  funext j
  cases j <;> rfl

theorem rehostTwice {G H I : List Ty} {e : Pgm} {a : Ty} (d : HCode G e a)
    (f : Route G H) (g : Route H I) :
    ((d.transport f).2.transport g) = d.transport (routeAfter f g) := by
  induction d generalizing H I with
  | lam p h =>
    simp only [Aperture.Tier.GentzenTypedECompositional.OnlineQuote.Higher.Code.transport]
    rw [h,routeAfter_push]
  | bind p q h j =>
    simp only [Aperture.Tier.GentzenTypedECompositional.OnlineQuote.Higher.Code.transport]
    rw [h,j,routeAfter_push]
  | _ => rfl

/-- Existing typed ThinMap lookup and the exact slot in the actual
emitted E renaming. This is occurrence equality, not formula equality. -/
theorem pullAt {F D : Frame} (m : ThinMap F D) {r : Role} {s : RichGentzen.Signed} (p : Read D r s) :
    (readParent m p).slot = (pull m).slot p.slot := by
  induction m with
  | nil =>
    have h := p.hit
    simp at h
  | cons q tail ih =>
    rcases p with ⟨i,hit⟩
    cases i with
    | zero => rfl
    | succ i => exact ih ⟨i,hit⟩

theorem readPull {root : StockTheoryLeafEnvelope.Root} {k : Nat} {C F D : Frame}
    (g : CEnv root k C F) (m : ThinMap F D) {r : Role} {s : RichGentzen.Signed} (p : Read D r s) :
    (g.pull m).read p = g.read (readParent m p) := by
  induction m with
  | nil =>
    have h := p.hit
    simp at h
  | cons q tail ih =>
    rcases p with ⟨i,hit⟩
    cases i with
    | zero =>
      have e := Option.some.inj hit
      cases e
      rfl
    | succ i => exact ih ⟨i,hit⟩

def LiveFits {root : StockTheoryLeafEnvelope.Root} {k : Nat} {C F : Frame} {G : List Ty}
    (rel : ∀ {s : RichGentzen.Signed}, Cell (Code root k) k C s → Data → Prop)
    (g : CEnv root k C F) (r : Route (layout F) G) (ρ : Env) : Prop :=
  ∀ {own : Role} {s : RichGentzen.Signed} (p : Read F own s), rel (g.read p) (ρ (r.slot p.slot))

theorem LiveFits.pulled {root : StockTheoryLeafEnvelope.Root} {k : Nat} {C F D : Frame} {G : List Ty}
    {rel : ∀ {s : RichGentzen.Signed}, Cell (Code root k) k C s → Data → Prop}
    {g : CEnv root k C F} {r : Route (layout F) G} {ρ : Env}
    (live : LiveFits (@rel) g r ρ) (m : ThinMap F D) :
    LiveFits (@rel) (g.pull m) (routeAfter (pull m) r) ρ := by
  intro own s p
  rw [readPull]
  simpa only [routeAfter,Function.comp_apply,pullAt] using live (readParent m p)

theorem LiveFits.received {root : StockTheoryLeafEnvelope.Root} {k : Nat} {C F : Frame} {G : List Ty}
    {rel : ∀ {s : RichGentzen.Signed}, Cell (Code root k) k C s → Data → Prop}
    {g : CEnv root k C F} {r : Route (layout F) G} {ρ : Env}
    {new : Row} {v : Cell (Code root k) k C new.sign} {x : Data}
    (old : LiveFits (@rel) g r ρ) (actual : rel v x) :
    LiveFits (@rel) (.cons v g) (r.push (signedTy new.sign)) (extend x ρ) := by
  intro own s p
  rcases p with ⟨i,hit⟩
  cases i with
  | zero =>
    have e : new = ⟨own,s⟩ := Option.some.inj hit
    cases e
    exact actual
  | succ j => exact old ⟨j,hit⟩

#print axioms rehostTwice
#print axioms LiveFits.pulled
#print axioms LiveFits.received
end Aperture.Tier.RigidLazyCompiler
