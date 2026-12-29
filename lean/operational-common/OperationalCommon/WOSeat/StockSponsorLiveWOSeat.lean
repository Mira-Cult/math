import OperationalCommon.WODirect.StockSponsorLiveWODirectStep
import OperationalCommon.WOCopies.StockSponsorLiveWOCopies


/-!
**Search terms** · locate the selected cut in the actual displayed proof
at every unfinished time. At termination there is a literal witness
at that same active leg. Unchosen siblings are not live permissions.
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
open Aperture.Graded (prefixOf)
open Aperture.Graded.Wide (literal)
open StockSponsor.Graph (Legal)
open Machine (online SampleOf answer site price charge body)
variable {o : Descent.Stream} {m : Nat} {x y : SampleOf s.reader}

open Pivot (Selected)
open StockTheoryLeafEnvelope (seek)

def tile (s : Source k) (x : SampleOf s.reader) :=
  Mixed.selected (view s x) x.saved.reverse

def old (s : Source k) (x : SampleOf s.reader) : Option Pf :=
  (tile s x).bind Mixed.finite

def offset (s : Source k) (x : SampleOf s.reader) :=
  let c := Mixed.focus .start x.saved.reverse
  if (site x.core).isSome then savedPath c else c.pivot

theorem here (s : Source k) (c : Cursor) (w : Z3Source.Site) (t : Mixed) :
    Mixed.selected (plug s c w t) w = some t := by
  induction w generalizing c with
  | nil => rw [plug,Mixed.selected]
  | cons j w ih => simp only [plug,leg,Mixed.selected,↓reduceIte,ih]

theorem awake (s : Source k) (x : SampleOf s.reader) (e : answer x.core = none) :
    ∃ p, old s x = some p ∧ Copy s p (offset s x) := by
  unfold old tile view offset
  simp only [e]
  split
  · rw [here]
    exact ⟨_,rfl,portCopy _ _⟩
  · rw [here]
    exact ⟨_,rfl,startCopy _ _⟩

theorem retired {n a b : Nat} (e : answer x.core = some (n,a,b)) :
    tile s x = some (.witness n a b) ∧ old s x = none := by
  have q : site x.core = none := by
    rcases x with ⟨⟨r,c,w⟩,u⟩
    cases r with
    | blocked => contradiction
    | run v l => cases l with
      | nil => rfl
      | cons => contradiction
  have u : tile s x = some (.witness n a b) := by
    simp only [tile,view,q,Option.isSome_none,Bool.false_eq_true,↓reduceIte,e,here]
  exact ⟨u,by rw [old,u]; rfl⟩

theorem atSeat {j P} (a : Carries s P j) (x : SampleOf s.reader) (e : answer x.core = none) :
    ∃ p, old s x = some p ∧ Selected P (context k) p (offset s x ++ j) ∧
      lookupScope ⟨context k,p⟩ (offset s x ++ j) = lookupScope ⟨context k,s.proof⟩ j := by
  obtain ⟨p,h,d⟩ := awake s x e
  exact ⟨p,h,d.charge a.1,d.same _⟩

theorem literalSeat {j P} (a : Carries s P j) (t : Pivot.Trim P (context k) s.proof) :
    ∃ (C : Ctx) (f : Fm) (l r : Pf), Pivot.Essential P C f l r ∧
      lookupScope ⟨context k,s.proof⟩ j = some (C,.cut f l r) ∧
      ∀ x : SampleOf s.reader, answer x.core = none →
        ∃ p, old s x = some p ∧
          Selected P (context k) p (offset s x ++ j) ∧
          ∃ b : Pivot.Address, seek ⟨context k,p⟩ (offset s x ++ j) = some b ∧
            b.sourcePath = offset s x ++ j ∧ b.ctx = C ∧ b.proof = .cut f l r := by
  obtain ⟨_,C,f,l,r,_,_,w,g,u⟩ := a
  refine ⟨C,f,l,r,g t,w,?_⟩
  intro z h
  obtain ⟨p,v,d⟩ := awake _ z h
  exact ⟨p,v,u _ _ d⟩

theorem charges (a : run s o m = some x) (b : run s o (m+1) = some y) :
    answer x.core = none ∧ (charge x.core y.core = 1 ↔ view s x ≠ view s y) := by
  obtain ⟨p,_,_⟩ := Machine.availableAt (i := s.reader) a
  obtain ⟨q,_,_⟩ := Machine.availableAt (i := s.reader) b
  unfold Machine.run at p q
  rw [Machine.walk,p] at q
  refine ⟨?_,?_⟩
  · rcases x with ⟨⟨r,c,w⟩,u⟩
    cases r with
    | blocked => contradiction
    | run v l =>
      cases l with
      | nil => contradiction
      | cons => rfl
  rcases (step a b).2.2.2.2.2 with ⟨e,r⟩|⟨_,e,r⟩
  · simp [e,r]
  · simp [e,r]

#print axioms literalSeat
#print axioms charges

end Direct

end StockSponsor.Live.WOEditor
