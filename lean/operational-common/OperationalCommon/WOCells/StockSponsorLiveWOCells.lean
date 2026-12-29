import OperationalCommon.WOExtract.StockSponsorLiveWOExtract


/-!
**Search terms** · back translation, finite consistent history,
record each queried address once. The two output cells are forced
members of the finite history.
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


abbrev History := List (Nat × Nat)

def Matches (L : History) (g : Oracle) := ∀ z ∈ L, g z.1 = z.2
def Known (L : History) (n : Nat) := ∃ x, (n,x) ∈ L
def Facts (L : History) := L.map fun z => entry z.1 z.2
def state (p : PR 2) (L : History) : Z3Source.Seq := ⟨packet :: Facts L,[output p]⟩

variable {g : Oracle} {L : History} {n x : Nat}

theorem Matches.change (e : Matches L g) (d : ¬Known L n) (x : Nat) :
    Matches ((n,x)::L) (fun j => if j = n then x else g j) := by
  intro v a
  rcases List.mem_cons.mp a with rfl|h
  · simp
  have ne : v.1 ≠ n := by
    rintro rfl
    exact d ⟨_,h⟩
  simp only [ite_eq_right ne]
  exact e v h

theorem Matches.fixed (e : Matches L g) (a : ∀ f, Matches L f → f n = x) : (n,x) ∈ L := by
  by_cases h : Known L n
  · obtain ⟨y,b⟩ := h
    rw [←a g e,e (n,y) b]
    exact b
  · have m := e.change h (x+1)
    have r := a (fun j => if j = n then x+1 else g j) (fun _ v => m _ (List.mem_cons_of_mem _ v))
    simp at r

theorem facts (e : Matches L g) (a : Solved p (Matches L)) :
    ∃ n x y, (n,x) ∈ L ∧ (n+1,y) ∈ L ∧ test p y x ≠ 1 := by
  obtain ⟨n,x,y,v⟩ := a
  exact ⟨n,x,y,e.fixed (fun r h => (v r h).1),e.fixed (fun r h => (v r h).2.1),(v g e).2.2⟩

theorem Reads.restrict (e : Reads p U t) (v : ∀ g, V g → U g) : Reads p V t := by
  induction t generalizing U V with
  | leaf => exact Solved.weaken e v
  | node f ih =>
    obtain ⟨j,u⟩ := e
    exact ⟨j,fun x => ih x (u x) fun g h => ⟨v g h.1,h.2⟩⟩

theorem Reads.skip {f : Nat → Tree Nat} (a : Reads p (cell (Matches L) n x) (f x))
    (e : (n,x) ∈ L) : Reads p (Matches L) (f x) :=
  a.restrict fun _ u => ⟨u,u _ e⟩

theorem Reads.record (a : Reads p (cell (Matches L) n x) t) :
    Reads p (Matches ((n,x)::L)) t :=
  a.restrict fun _ u =>
    ⟨fun _ v => u _ (List.mem_cons_of_mem _ v),u _ (List.mem_cons_self ..)⟩

end Dialogue

end StockSponsor.Live.WOEditor
