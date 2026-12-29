import OperationalCommon.WOAccounting.StockSponsorLiveWOAccounting
import OperationalCommon.WOBare.StockSponsorLiveWOBare
import OperationalCommon.WOStrategy.StockSponsorLiveWOStrategy
import FiniteOrderAnalysis.Internal.ApertureWideRawRank


/-!
**Search terms** · sharp cofinality of the original-proof generated demand
interpreter at each finite order and the union. Query-only, proof-edit
only and full physical ranks. Simultaneous lower bound for every
deterministic finite batch strategy, including arbitrary skipped indices.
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

open Tree

/-- Independent definitions of the three observation modes. -/
structure Image (i : Target.Input k) (v e f : Tree Nat) : Prop where
  read : Decode.compile k i.proof = some i
  visible : Edits i .start v
  edits : Kept (body i) (initial (grade i) (width i)) e
  full : Full (body i) (initial (grade i) (width i)) f

theorem image (h : 2 ≤ k) (i : Target.Input k) :
    Image i (Target.tree i false) (expanded (Target.tree i false)) (Target.tree i true) :=
  ⟨Decode.complete i,actual h i,actualEdits h i,(driven h i).full⟩

variable {v e f t : Tree Nat}

theorem Image.exact (r : Image i v e f) (h : 2 ≤ k) :
    v = Target.tree i false ∧ e = expanded v ∧ f = Target.tree i true := by
  have a := image h i
  have q := Mixed.unique r.visible a.visible (fun _ _ => Iff.rfl)
  exact ⟨q,q.symm ▸ r.edits.unique a.edits,r.full.unique a.full⟩

theorem Image.order (r : Image i v e f) (h : 2 ≤ k) (full : Bool) :
    v ≼ e ∧ e ≼ f ∧ Earlier f (Levels.level k full) := by
  obtain ⟨_,rfl,w⟩ := r.exact h
  exact ⟨visibleLower _,r.edits.upper r.full,w.symm ▸ Rounds.bounded h i true full⟩

/-- The lower bound is forced by genuine output demand. It already
holds at the query projection for *every* implementation of the task. -/
theorem hard (h : 2 ≤ k) {full} (l : Earlier t (Levels.level k full)) :
    ∃ i : Target.Input k, ∃ v e f, Image i v e f ∧
      Rounds.Forces i.code t ∧ Rounds.Hard i.code t ∧
      Earlier t v ∧ Earlier t e ∧ Earlier t f := by
  obtain ⟨i,u⟩ := (Rounds.demands h _ _).mp l
  have b := image h i
  have c := u _ (Rounds.pays i)
  obtain ⟨p,q,_⟩ := b.order h full
  exact ⟨i,_,_,_,b,u,u.hard,c,fun a => c (Tree.trans p a),
    fun a => c (Tree.trans p (Tree.trans q a))⟩

inductive Mode where
  | reads | changes | instructions

def rank : Mode → Tree Nat → Tree Nat → Tree Nat → Tree Nat
  | .reads, a, _, _ => a
  | .changes, _, a, _ => a
  | .instructions, _, _, a => a

def Achieved (k : Nat) (m : Mode) (t : Tree Nat) :=
  ∃ (p : Pf) (i : Target.Input k), Decode.compile k p = some i ∧
    ∃ v e f, Image i v e f ∧ Earlier t (rank m v e f)

/-- Equality of strict downward closures. No requirement that each
individual rank be attained exactly. -/
theorem level (h : 2 ≤ k) (m : Mode) (t : Tree Nat) (full : Bool) :
    Achieved k m t ↔ Earlier t (Levels.level k full) := by
  constructor
  · rintro ⟨p,i,_,v,e,f,b,l⟩ a
    obtain ⟨v',e',f'⟩ := b.order h full
    apply l
    apply Tree.trans _ a
    cases m with
    | reads => exact Tree.trans v' (Tree.trans e' f'.le)
    | changes => exact Tree.trans e' f'.le
    | instructions => exact f'.le
  · intro a
    obtain ⟨i,v,e,f,b,_,_,l,j,q⟩ := hard h a
    exact ⟨_,i,b.read,v,e,f,b,by cases m <;> assumption⟩

theorem omegaLevel (m : Mode) (t : Tree Nat) (full : Bool) :
    (∃ k, 2 ≤ k ∧ Achieved k m t) ↔ Earlier t (Levels.horizon full) := by
  constructor
  · rintro ⟨k,h,b⟩ s
    exact (level h m t full).mp b (Tree.trans (Rounds.inside _ _) s)
  · intro a
    obtain ⟨k,h,b⟩ := (Rounds.union _ _).mp a
    exact ⟨k,h,(level h m t full).mpr ((Rounds.demands h t full).mpr b)⟩

theorem literalLevel (m : Mode) (t : Tree Nat) :
    (∃ k, 2 ≤ k ∧ Achieved k m t) ↔ Earlier t (Descent.descent literalOrder) := by
  rw [omegaLevel m t true]
  have s := Graded.Wide.exactLiteral true
  exact ⟨fun a b => a (Tree.trans s.2 b),fun a b => a (Tree.trans s.1 b)⟩

#print axioms hard
#print axioms level
#print axioms omegaLevel
#print axioms literalLevel

end Machine

end StockSponsor.Live.WOEditor
