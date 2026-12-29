import OperationalCommon.WODemand.StockSponsorLiveWODemand
import OperationalCommon.WOEssential.StockSponsorLiveWOEssential


/-!
**Search terms** · input without an introduced cut. The port is the author's
original demand proof. Preserve a particular actual pivot at its exact
internal address across suspension, all numeral premises and reentry.
-/
namespace StockSponsor.Live.WOEditor
open Z3Source Aperture
open Aperture.Bridge (PR test)

open Tier.Source
open StockInferVisitBound (nodes)
open StockTheoryLeafEnvelope (Root)
open StockIndexedSourceScopedRoute (lookupScope)

namespace Direct

variable {k : Nat} {s : Source k} {c : Cursor}

open Pivot (locate Selected Trim Essential Address)

def retain (s : Source k) : Cursor → Pf
  | .start => s.proof
  | .first x => .unfocusL 1 (.wkL (entry 0 x) s.proof)
  | .edge n _ y => .unfocusL 1 (.wkL (entry (n+1) y) s.proof)

def live (s : Source k) (c : Cursor) := c.trim (retain s c)
def hold (s : Source k) (c : Cursor) := Pf.wkL (.ex .nat (Cursor.cell c.index)) (retain s c)
def showPort (s : Source k) (c : Cursor) := c.request (hold s c)
def savedPath (c : Cursor) := c.holePath ++ [0] ++ c.keepPath

theorem retainOK (s : Source k) (c : Cursor) :
    infer (context k) (retain s c) = some (c.side s.code) := by
  have h : infer (context k) s.proof = some ⟨[packet],[output s.code]⟩ := s.checked
  cases c <;> simp only [Cursor.side,Cursor.keep,retain,infer,h,entryOK s.level,↓reduceIte,
    insertAt?,Option.map_some]

theorem liveOK (s : Source k) (c : Cursor) :
    infer (context k) (live s c) = some (c.goal s.code) :=
  Cursor.trimOK s.level _ _ (retainOK s c)

theorem holdOK (s : Source k) (c : Cursor) :
    infer (context k) (hold s c) = some (c.hole s.code) := by
  simp only [hold,infer,retainOK,Cursor.side,Cursor.hole,Cursor.cellOK s.level,↓reduceIte]

theorem portOK (s : Source k) (c : Cursor) :
    infer (context k) (showPort s c) = some (c.goal s.code) :=
  Cursor.requestOK s.level _ _ (holdOK s c)

/-- The same proof is found in the same context, and every filter's
selected internal position is carried with the indicated prefix. -/
structure Copy (s : Source k) (p : Pf) (path : Z3Source.Site) : Prop where
  checked : ∃ t, infer (context k) p = some t
  root : owned (context k) p path s.proof
  track : ∀ P (j : Z3Source.Site), locate P s.proof = some j → locate P p = some (path ++ j)

theorem startCopy (s : Source k) (c : Cursor) : Copy s (live s c) c.pivot := by
  refine ⟨⟨_,liveOK s c⟩,?_,?_⟩
  · unfold owned StockTheoryLeafEnvelope.seek
    rw [liveOK]
    cases c <;> exact ⟨_,rfl,rfl,rfl,rfl,rfl⟩
  · intro P j h
    cases c <;> simp only [live,Cursor.pivot,Cursor.keepPath,Cursor.stripPath,Cursor.trim,
      retain,locate,h,Option.map_some] <;> rfl

theorem portCopy (s : Source k) (c : Cursor) : Copy s (showPort s c) (savedPath c) := by
  refine ⟨⟨_,portOK s c⟩,?_,?_⟩
  · unfold owned StockTheoryLeafEnvelope.seek
    rw [portOK]
    cases c <;> exact ⟨_,rfl,rfl,rfl,rfl,rfl⟩
  · intro P j h
    cases c <;> simp only [showPort,Cursor.request,Cursor.trim,hold,retain,locate,h,Option.map_some] <;> rfl

theorem holdCopy (s : Source k) (c : Cursor) : Copy s (hold s c) (0::c.keepPath) := by
  refine ⟨⟨_,holdOK s c⟩,?_,?_⟩
  · unfold owned StockTheoryLeafEnvelope.seek
    rw [holdOK]
    cases c <;> exact ⟨_,rfl,rfl,rfl,rfl,rfl⟩
  · intro P j h
    cases c <;> simp only [hold,retain,locate,h,Option.map_some] <;> rfl

variable {p : Pf} {v j : Z3Source.Site} {P : Fm → Bool}

theorem Copy.same (a : Copy s p v) (w : Z3Source.Site) :
    lookupScope ⟨context k,p⟩ (v ++ w) = lookupScope ⟨context k,s.proof⟩ w := by
  have u := a.root.lookup
  unfold lookupScope at *
  rw [List.foldlM_append,u]
  rfl

theorem Copy.charge (a : Copy s p v) (u : Selected P (context k) s.proof j) :
    Selected P (context k) p (v ++ j) := by
  obtain ⟨_,h⟩ := a.checked
  exact Pivot.make h (a.track P j u.chosen)

end Direct

end StockSponsor.Live.WOEditor
