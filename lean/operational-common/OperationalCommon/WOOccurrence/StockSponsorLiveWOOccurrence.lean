import OperationalCommon.WOCursor.StockSponsorLiveWOCursor
import GuardedSequentEditor.Occurrence.ScopedRoute


/-!
**Search terms** · original stock occurrence at every demand, all three
scoped slots of the renewal, cut pivot and totality opening. Paths
are positions in the actual intermediate Stock proofs.
-/
namespace StockSponsor.Live.WOEditor
open Z3Source Aperture
open Aperture.Bridge (PR test)

open Tier.Source
open StockTheoryLeafEnvelope (Root seek)
open StockIndexedSourceScopedRoute (lookupScope)

variable {k : Nat}

def owned (C : Ctx) (q : Pf) (a : Site) (p : Pf) : Prop :=
  ∃ j, seek ⟨C,q⟩ a = some j ∧ j.ctx = C ∧ j.proof = p ∧ j.sourcePath = a ∧ j.binders = []

theorem owned.lookup {C q a p} (w : owned C q a p) :
    lookupScope ⟨C,q⟩ a = some (C,p) := by
  obtain ⟨j,h,r,s,_,_⟩ := w
  rw [StockIndexedSourceScopedRoute.lookupExact h,r,s]

theorem top (i : Target.Input k) :
    lookupScope ⟨Ctx.empty k,shell i.code (knot i)⟩ [0,0,0,0,0,0] =
      some (context k,i.proof) := rfl

namespace Cursor

def stripPath : Cursor → Site
  | .start => []
  | .first _ => [0]
  | .edge _ _ _ => [0,0,0]

def keepPath : Cursor → Site
  | .start => []
  | _ => [0,0]

def pivot (c : Cursor) := c.stripPath ++ c.keepPath
def holePath (c : Cursor) := c.stripPath ++ [0,0,0]

def active (c : Cursor) := c.pivot ++ [0,0,0,0]

def expose (i : Target.Input k) (c : Cursor) := c.request (suspend i c)

theorem exposeOK (g : 2 ≤ k) (i : Target.Input k) (c : Cursor) :
    infer (context k) (expose i c) = some (goal i.code c) :=
  requestOK g _ _ (suspendOK g i c)

/-- Literal old cut, the original Stock proof on its left and the
eigenvariable specialization on its right. -/
theorem sponsor (g : 2 ≤ k) (i : Target.Input k) (c : Cursor) :
    owned (context k) (pending i c) c.pivot (knot i) ∧
    owned (context k) (pending i c) c.active i.proof ∧
    owned (context k) (pending i c) (c.pivot ++ [1]) (demand i.code) := by
  unfold owned seek
  rw [pendingOK g]
  cases c <;> exact ⟨⟨_,rfl,rfl,rfl,rfl,rfl⟩,⟨_,rfl,rfl,rfl,rfl,rfl⟩,
    ⟨_,rfl,rfl,rfl,rfl,rfl⟩⟩

theorem slot (g : 2 ≤ k) (i : Target.Input k) (c : Cursor) :
    owned (context k) (expose i c) c.holePath (suspend i c) ∧
    owned (context k) (expose i c) (c.holePath ++ [0] ++ c.keepPath ++ [0,0,0,0]) i.proof := by
  unfold owned seek
  rw [exposeOK g]
  cases c <;> exact ⟨⟨_,rfl,rfl,rfl,rfl,rfl⟩,⟨_,rfl,rfl,rfl,rfl,rfl⟩⟩

/-- Replace precisely that suspended port by the numeral premise.
There is no equality test on the printing of the two graph entries. -/
structure Issue (i : Target.Input k) (c : Cursor) : Prop where
  productive : c.More i.code
  before : infer (context k) (pending i c) = some (goal i.code c)
  pivotHere : owned (context k) (pending i c) c.pivot (knot i)
  left : owned (context k) (pending i c) c.active i.proof
  right : owned (context k) (pending i c) (c.pivot ++ [1]) (demand i.code)
  after : infer (context k) (expose i c) = some (goal i.code c)
  portHere : owned (context k) (expose i c) c.holePath (suspend i c)
  saved : owned (context k) (expose i c) (c.holePath ++ [0] ++ c.keepPath ++ [0,0,0,0]) i.proof
  wait : infer (context k) (suspend i c) = some (hole i.code c)
  resume : ∀ y, infer (context k) (pending i (c.read y)) =
      some ⟨(cell c.index).subst .nat 0 (.num (Names.numeral y)) ::
        (c.side i.code).ant,(c.side i.code).suc⟩ ∧
      owned (context k) (pending i (c.read y)) (c.read y).active i.proof

theorem issue (g : 2 ≤ k) (i : Target.Input k) (c : Cursor) (h : c.More i.code) : Issue i c := by
  obtain ⟨a,b,d⟩ := sponsor g i c
  obtain ⟨q,r⟩ := slot g i c
  refine ⟨h,pendingOK g i c,a,b,d,exposeOK g i c,q,r,suspendOK g i c,?_⟩
  intro y
  refine ⟨?_,(sponsor g i _).2.1⟩
  rw [pendingOK g,reply,instantiateAt]
  rfl

end Cursor

end StockSponsor.Live.WOEditor
