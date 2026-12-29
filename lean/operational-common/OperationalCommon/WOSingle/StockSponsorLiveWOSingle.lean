import OperationalCommon.WOOnline.StockSponsorLiveWOOnline


/-!
**Search terms** · one graph instruction per individual mixed edit, expose the
totality instance on arrival at the query, replace at the query itself.
A call and observation follow every ask. Logging suffices for the
complete displayed proof, including the saved siblings.
-/
namespace StockSponsor.Live.WOEditor
open Z3Source Aperture
open Aperture.Bridge (PR test)

open Tier.Source
open Aperture.Graded
open Aperture.Graded.Realize (Shows)
open Aperture.KB (Word)
open StockSponsor.Graph (follow Legal)
open StockSponsor.Graph.Numeric (yes)
open Aperture.Graded.Wide (literal literalOrder)

namespace Machine

variable {k g d K : Nat} {i : Target.Input k} {b : Graded.Raw.Body g d}

variable {x y : Frame g d} {o : Descent.Stream} {t u : Tree Nat}

def exposed (i : Target.Input k) (r : List Nat) :=
  Mixed.plug i .start r (Mixed.waiting i (Mixed.focus .start r))

def front (i : Target.Input k) (o : Descent.Stream) (x : Frame g d) :=
  if (site x).isSome then exposed i (record o x) else display i o x

def snapshot (i : Target.Input k) (z : Log g d) :=
  if (site z.core).isSome then exposed i z.saved.reverse else render i z

theorem frontExact : snapshot i (log o x) = front i o x := by
  unfold snapshot front
  rw [displayed]
  simp only [log,List.reverse_reverse]

def entryCost (x : Frame g d) : Nat := if (site x).isSome then 1 else arrival x

theorem atMost (x : Frame g d) : entryCost x ≤ 1 := by
  unfold entryCost arrival
  split <;> try split
  all_goals decide

theorem noSite (h : ¬ Waiting x) : site x = none := by
  unfold site
  split
  · exact False.elim (h ⟨_,_,_,by assumption⟩)
  · rfl

theorem exposedHere (a : Placed i b K o x) (q : Waiting x) :
    Cursor.Issue i x.cursor ∧ front i o x = exposed i (record o x) ∧ entryCost x = 1 := by
  obtain ⟨_,_,l⟩ := a.tree
  cases l with
  | done =>
    obtain ⟨_,_,_,e⟩ := q
    cases e
  | privateStep p =>
    obtain ⟨_,_,_,e⟩ := q
    cases e
    contradiction
  | ask v _ => exact ⟨v,rfl,rfl⟩

theorem enter (a : Placed i b K o x) :
    Path i (pending i o x) (front i o x) (entryCost x) := by
  by_cases q : Waiting x
  · obtain ⟨v,p,e⟩ := exposedHere a q
    rw [p,e]
    have w : Cursor.Issue i (Mixed.focus .start (record o x)) := a.cursor.symm ▸ v
    exact .cons a.ready (Mixed.inside a.trail (.expose w))
      (.refl (Mixed.plugged a.trail (Mixed.splice w).2.2.2.2.1))
  · unfold front entryCost
    rw [noSite q]
    exact arrivalPath a

theorem followAsk (q : Waiting x) (e : frame b x o = some y) :
    site y = none ∧ answer y = none := by
  rcases x with ⟨s,c,w⟩
  obtain ⟨v,f,l,h⟩ := q
  change s = _ at h
  subst s
  have eq : child b v l f c w (o c.index) = y := Option.some.inj e
  subst y
  exact ⟨rfl,rfl⟩

/-- An actual transition either leaves the proof unchanged or applies
one genuine contextual mixed edit. No multi-edit frame is required. -/
def charge (x y : Frame g d) := if (site x).isSome then 1 else entryCost y

theorem single (le : g ≤ K) (a : Placed i b K o x) (e : frame b x o = some y) :
    charge x y ≤ 1 ∧ Path i (front i o x) (front i o y) (charge x y) := by
  obtain ⟨r,s⟩ := step le a e
  cases s with
  | silent h p =>
    have u : front i o x = pending i o y := by
      unfold front
      rw [noSite h]
      change display i o x = _
      rw [a.fresh e]
      unfold pending record
      rw [p]
    rw [u,charge,noSite h]
    exact ⟨atMost _,enter r⟩
  | read q v j _ =>
    have h : (site x).isSome = true := by
      obtain ⟨_,_,_,b⟩ := q
      unfold site
      rw [b]
      rfl
    have c : front i o y = pending i o y := by
      obtain ⟨r,s⟩ := followAsk q e
      unfold front display
      rw [r,s]
      rfl
    have m : record o y = record o x ++ [o x.cursor.index] := by
      unfold record
      rw [j,Cursor.position,snoc]
    have d := Mixed.dispatch a.trail (a.cursor.symm ▸ v) (o x.cursor.index)
    rw [charge,h,ite_eq_left rfl,c]
    refine ⟨Nat.le_refl _,.cons (enter a).checked.2 ?_ (.refl r.ready)⟩
    rw [(exposedHere a q).2.1]
    unfold pending
    rw [m]
    exact d.2.2.1

theorem logStep {m} {v w : Log (grade i) (width i)} (h : 2 ≤ k)
    (p : online (body i) o m = some v) (q : online (body i) o (m+1) = some w) :
    Legal (price i v.core) ∧ Legal (price i w.core) ∧
    test literal (price i w.core) (price i v.core) = 1 ∧
    charge v.core w.core ≤ 1 ∧
    Path i (snapshot i v) (snapshot i w) (charge v.core w.core) := by
  obtain ⟨a,v₁,v₂⟩ := availableAt (i := i) p
  obtain ⟨c,w₁,w₂⟩ := availableAt (i := i) q
  have e := allFrames h a c
  unfold run at a c
  rw [walk,a] at c
  refine ⟨e.1,e.2.1,e.2.2.1,?_⟩
  unfold snapshot
  rw [v₁,v₂,w₁,w₂]
  exact single (gradeOK i) (walked h a) c

#print axioms logStep

end Machine

end StockSponsor.Live.WOEditor
