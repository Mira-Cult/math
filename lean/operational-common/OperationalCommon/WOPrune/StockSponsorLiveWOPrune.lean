import OperationalCommon.WOFrom.StockSponsorLiveWOFromCells


/-!
**Search terms** · arbitrary point strategies and focused cut-free proofs
have the same rank thresholds for each individual sentence.
Prune inconsistent repeats and only ask genuinely new addresses.
-/
namespace StockSponsor.Live.WOEditor
open Z3Source Aperture
open Aperture.Bridge (PR test)


namespace Dialogue

open Model (holds add substFm term)
open Batch (Oracle)
open Names (numeral)

variable {k : Nat} {p : PR 2} {t u : Tree Nat} {D : Ctx} {q : Z3Source.Seq}
  {a : Fm} {U V : Rounds.InputSet}

variable {g : Oracle} {L : History} {n x : Nat}

theorem construct (h : 2 ≤ k) (m : Matches L g) (a : Reads p (Matches L) t) :
    ∃ u, Normal k (context k) (state p L) u ∧ u ≼ t := by
  induction t generalizing L g with
  | leaf => exact ⟨_,answer h m a,trivial⟩
  | node f ih =>
    obtain ⟨j,d⟩ := a
    by_cases b : Known L j
    · obtain ⟨x,e⟩ := b
      obtain ⟨v,r,s⟩ := ih x m (Reads.skip (f := f) (d x) e)
      exact ⟨v,r,Tree.trans s (Tree.child f x)⟩
    · have sub (x : Nat) := ih x (m.change b x) (d x).record
      let r := fun x => Classical.choose (sub x)
      have eq (x) : Normal k (context k) (state p ((j,x)::L)) (r x) ∧ r x ≼ f x :=
        Classical.choose_spec (sub x)
      exact ⟨.node r,question h j (fun x => (eq x).1),fun x => ⟨x,(eq x).2⟩⟩

def all : Rounds.InputSet := fun _ => True

theorem build (h : 2 ≤ k) (a : Reads p all t) :
    ∃ u, Normal k (context k) (Cursor.goal p .start) u ∧ u ≼ t := by
  have m : Matches [] (fun _ => 0) := by simp [Matches]
  exact construct h m (a.restrict (fun _ _ => trivial))

theorem point (h : 2 ≤ k) (p : PR 2) (t : Tree Nat) :
    (∃ u, Normal k (context k) (Cursor.goal p .start) u ∧ u ≼ t) ↔
      ∃ u, Reads p all u ∧ u ≼ t := by
  constructor
  · rintro ⟨u,q,e⟩
    exact ⟨u,dialogue q,e⟩
  · rintro ⟨u,q,e⟩
    obtain ⟨r,d,w⟩ := build h q
    exact ⟨r,d,Tree.trans w e⟩

theorem sentencePoint (h : 2 ≤ k) (p : PR 2) (t : Tree Nat) :
    (∃ u, Normal k (Ctx.empty k) ⟨[],[sentence p]⟩ u ∧ u ≼ t) ↔
      ∃ u, Reads p all u ∧ u ≼ t := by
  rw [←point h]
  exact exists_congr fun _ => and_congr_left fun _ => ⟨openProof,Normal.outer h p⟩

#print axioms sentencePoint

end Dialogue

end StockSponsor.Live.WOEditor
