import OperationalCommon.WODelivery.StockSponsorLiveWODelivery
import OperationalCommon.WORounds.StockSponsorLiveWORounds


/-!
**Search terms** · every reachable real graph question, transfer between reply
streams, cofinal primitive-recursive child operation, the same continued
proof hole, suspended raw stack and editor step.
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

open Aperture.Code (unary)
open StockSponsor.Graph.Numeric (queryBit)
open Rounds (Same)
variable {o r : Descent.Stream} {m : Nat} {x y : Frame g d}

theorem delta (e : frame b x o = some y) :
    (y.cursor.index = x.cursor.index ∧ ∀ r, frame b x r = some y) ∨
    y.cursor.index = x.cursor.index+1 := by
  rcases x with ⟨s,c,w⟩
  cases s with
  | blocked => contradiction
  | run v l =>
    cases l with
    | nil => contradiction
    | cons op l =>
      cases p : Graded.Raw.visible op <;>
        simp only [frame,tick,p,Bool.false_eq_true,↓reduceIte,Option.some.injEq] at e <;>
        subst y
      · exact .inl ⟨rfl,fun _ => by simp only [frame,tick,p,Bool.false_eq_true,↓reduceIte]⟩
      · exact .inr (Cursor.position _ _)

theorem stable (a : walk b o m = some x) (p : Same x.cursor.index o r) :
    walk b r m = some x := by
  induction m generalizing x with
  | zero => exact a
  | succ m ih =>
    rw [walk,Option.bind_eq_some_iff] at a
    obtain ⟨v,w,e⟩ := a
    rw [walk]
    rcases delta e with ⟨l,h⟩ | l
    · rw [ih w (l ▸ p)]
      exact h r
    · rw [ih w (fun j e => p j (by omega))]
      unfold frame at e
      rw [p _ (by omega)] at e
      exact e

def replace (o : Descent.Stream) (j n : Nat) : Descent.Stream :=
  fun i => if j = i then n else o i

theorem available (o : Descent.Stream) (j n : Nat) :
    Same j o (replace o j n) ∧ (replace o j n) j = n :=
  ⟨fun _ h => (ite_eq_right (Nat.ne_of_gt h)).symm,ite_eq_left rfl⟩

structure Fan (i : Target.Input k) (o : Descent.Stream) (m : Nat) (x : StateOf i)
    (p : Graph.Port (k-2) (width i) x.word) (y : Nat → StateOf i) : Prop where
  issue : Cursor.Issue i x.cursor
  bit : unary queryBit (price i x) = 1
  prior : run i o m = some x
  replay : ∀ r, Same x.cursor.index o r →
    run i r m = some x ∧ run i r (m+1) = some (y (r x.cursor.index))
  actual : ∀ j, tick (body i) x j = some (y j) ∧ (y j).cursor = x.cursor.read j
  stack : ∀ j, Graded.Raw.project (y j).raw = p.resume j
  child : ∀ j, price i (y j) = test Graph.Numeric.answer (price i x) j
  legal : ∀ j, Legal (price i (y j))
  down : ∀ j, test literal (price i (y j)) (price i x) = 1
  increasing : ∀ j l, test literal (price i (y j)) (price i (y l)) = 1 ↔ j < l
  cofinal : ∀ z, test literal z (price i x) = 1 →
    test literal z (price i (y (z+1))) = 1

theorem fundamental {x : StateOf i} (h : 2 ≤ k) (a : run i o m = some x) (q : Waiting x) :
    ∃ p y, Fan i o m x p y := by
  have u := walked h a
  rcases x with ⟨s,c,w⟩
  obtain ⟨v,f,l,r⟩ := q
  change s = _ at r
  subst s
  let p : Graph.Port (k-2) (width i) w := ⟨_,_,_,u.hit⟩
  let y := child (body i) v l f c w
  have z : Cursor.Issue i c := by
    obtain ⟨_,_,d⟩ := u.tree
    cases d with
    | privateStep b => contradiction
    | ask e _ => exact e
  refine ⟨p,y,z,(Graph.Numeric.query_exact _ _ _).mpr ⟨p⟩,a,?_,fun _ => ⟨rfl,rfl⟩,?_,
    fun _ => (Graph.Numeric.answer_exact _ _ _ _).symm,fun j => Graph.live (p.advance j),
    fun j => yes.mpr (p.smaller j),fun j l => yes.trans (p.increasing j l),
    fun _ b => yes.mpr (p.cofinal (yes.mp b))⟩
  · intro t e
    have same := stable a e
    refine ⟨same,?_⟩
    unfold run
    rw [walk,same]
    rfl
  · intro j
    have l := (Hit.step (gradeOK i) u.hit (n := j) (y := y j) rfl).1
    exact Option.some.inj (l.symm.trans (p.advance j))

end Machine

end StockSponsor.Live.WOEditor
