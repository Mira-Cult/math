import OperationalCommon.WOKept.StockSponsorLiveWOKept


/-!
**Search terms** · irreflexivity of live proof edits through the whole zipper,
exact count of changed displays, no credit for passive replays. Number
of edits up to and including delivery is twice the number of sampled
values plus one.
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

theorem changed {s v : Mixed} (a : Mixed.Edit i s v) : s ≠ v := by
  induction a with
  | expose | finish => intro e; contradiction
  | replace => intro e; cases e
  | @under c j p q _ _ ih =>
    intro e
    apply ih
    have s := congrArg (fun m => Mixed.selected m [j]) e
    simpa only [Mixed.layer,Mixed.selected,Mixed.choose,↓reduceIte,Option.some.injEq] using s

theorem precise {s v : Mixed} {n : Nat} (h : Path i s v n) (p : n ≤ 1) :
    (s = v ∧ n = 0) ∨ (Mixed.Edit i s v ∧ s ≠ v ∧ n = 1) := by
  cases h with
  | refl => exact .inl ⟨rfl,rfl⟩
  | cons _ e w =>
    cases w with
    | refl => exact .inr ⟨e,changed e,rfl⟩
    | cons => omega

def tally (x : Frame g d) := 2*x.cursor.index + entryCost x

theorem update (h : Placed i b K o x) (e : frame b x o = some y) (s : Shift i o x y) :
    tally y = tally x + charge x y := by
  unfold tally charge
  have z : arrival x = 0 := by
    obtain ⟨_,_,d⟩ := h.tree
    cases d with
    | done => contradiction
    | privateStep | ask => rfl
  cases s with
  | silent u p =>
    rw [p]
    simp only [entryCost,noSite u,Option.isSome_none,Bool.false_eq_true,↓reduceIte,z,Nat.add_zero]
  | read u _ p _ =>
    obtain ⟨r,a⟩ := followAsk u e
    have c : (site x).isSome = true := by
      obtain ⟨_,_,_,w⟩ := u
      unfold site
      rw [w]
      rfl
    rw [p,Cursor.position]
    simp only [entryCost,c,r,arrival,a,Option.isSome_none,Bool.false_eq_true,↓reduceIte]
    omega

theorem history {m} {x : StateOf i} (h : 2 ≤ k) (a : run i o m = some x) :
    Path i (Mixed.pending i .start) (front i o x) (tally x) := by
  induction m generalizing x with
  | zero =>
    cases a
    exact .refl (start h i o).ready
  | succ m ih =>
    unfold run at a
    rw [walk,Option.bind_eq_some_iff] at a
    obtain ⟨w,p,e⟩ := a
    have q := walked h p
    rw [update q e (step (gradeOK i) q e).2,Nat.add_comm]
    exact (ih p).append (single (gradeOK i) q e).2

/-- The executable log has precisely these sampled numbers and all
the actual changes of the whole display are paid. -/
theorem total (h : 2 ≤ k) (i : Target.Input k) (o : Descent.Stream) :
    ∃ m z n, online (body i) o m = some z ∧ online (body i) o (m+1) = none ∧
      Legal (price i z.core) ∧ answer z.core = some (n,o n,o (n+1)) ∧
      Failure.Bad (test i.code) o n ∧ z.saved.reverse = Graded.prefixOf (n+2) o ∧
      Closing i n (o n) (o (n+1)) ∧
      Mixed.selected (snapshot i z) z.saved.reverse = some (.witness n (o n) (o (n+1))) ∧
      Path i (Mixed.pending i .start) (snapshot i z) (2*(n+2)+1) := by
  obtain ⟨m,x,n,a,b,l,_,e,hf,hc,r,w⟩ := delivered h i o
  have v := history h a
  have d : front i o x = display i o x ∧ tally x = 2*(n+2)+1 := by
    rcases x with ⟨s,c,u⟩
    cases s with
    | blocked => contradiction
    | run y q =>
      cases q with
      | cons => contradiction
      | nil =>
        cases c with
        | start | first => contradiction
        | edge =>
          simp only [answer,Option.some.injEq,Prod.mk.injEq] at e
          obtain ⟨rfl,_,_⟩ := e
          exact ⟨rfl,rfl⟩
  refine ⟨m,log o x,n,?_,?_,l,e,hf,(List.reverse_reverse _).trans r,hc,?_,?_⟩
  · unfold run at a
    rw [onlineExact,a]
    rfl
  · unfold run at b
    rw [onlineExact,b]
    rfl
  · rw [frontExact,d.1]
    simpa only [log,List.reverse_reverse] using w
  · rw [frontExact,←d.2]
    exact v

#print axioms total

end Machine

end StockSponsor.Live.WOEditor
