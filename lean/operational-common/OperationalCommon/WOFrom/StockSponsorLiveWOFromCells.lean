import OperationalCommon.WOCells.StockSponsorLiveWOCells


/-!
**Search terms** · reassemble arbitrary point queries as focused
numeral-left inferences. Construct answer leaves from recorded
entries in any positions, including nonconsecutive reads.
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

def Proper (k : Nat) (l : List Fm) := Model.side (fun a => a.wf (context k) = true) l

theorem ready (h : 2 ≤ k) (L : History) : Proper k (packet :: Facts L) := by
  rw [Proper,add]
  refine ⟨packetOK h,fun a e => ?_⟩
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp e
  exact entryOK h _ _

theorem canAsk (h : 2 ≤ k) (L : History) (p : PR 2) :
    (state p L).wf (context k) = true := by
  simp only [state,Z3Source.Seq.wf,List.all_cons,List.all_nil,Bool.and_eq_true]
  exact ⟨⟨packetOK h,List.all_eq_true.mpr (add.mp (ready h L)).2⟩,(scope h _).2,trivial⟩

theorem extend {l : List Fm} (e : Proper k l)
    (d : Normal k (context k) ⟨[],[a]⟩ .leaf) :
    Normal k (context k) ⟨l,[a]⟩ .leaf := by
  induction l with
  | nil => exact d
  | cons b xs ih => exact .wkL (add.mp e).1 (ih (add.mp e).2)

theorem idHead {l : List Fm} (e : Proper k l) (v : a.wf (context k) = true) :
    Normal k (context k) ⟨a::l,[a]⟩ .leaf := by
  induction l with
  | nil => exact .id v
  | cons b xs ih => exact Normal.swap (.wkL (add.mp e).1 (ih (add.mp e).2))

theorem init {l : List Fm} (e : Proper k l) (v : a ∈ l) :
    Normal k (context k) ⟨l,[a]⟩ .leaf := by
  induction l with
  | nil => contradiction
  | cons b xs ih =>
    rcases List.mem_cons.mp v with rfl|h
    · exact idHead (add.mp e).2 (add.mp e).1
    · exact .wkL (add.mp e).1 (ih (add.mp e).2 h)

theorem useCell (h : 2 ≤ k) (v : (n,x) ∈ L) :
    Normal k (context k) ⟨packet :: Facts L,[entry n x]⟩ .leaf :=
  init (ready h L) (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(n,x),v,rfl⟩))

theorem answer (h : 2 ≤ k) (m : Matches L g) (a : Solved p (Matches L)) :
    Normal k (context k) (state p L) .leaf := by
  obtain ⟨n,x,y,l,r,b⟩ := facts m a
  have i : (Fm.ex .nat (firstBody p)).wf (context k) = true := (scope h p).2
  have j : (Fm.ex .nat (secondBody p n)).wf (context k) = true := instanceOK h n i
  have u : (Fm.ex .nat (thirdBody p n x)).wf (context k) = true := instanceOK h x j
  apply Normal.exR i (witnessOK h n)
  apply Normal.exR j (witnessOK h x)
  apply Normal.exR u (witnessOK h y)
  rw [instantiate]
  exact .andR (useCell h l) (.andR (useCell h r) (extend (ready h L) (.refute h b)))

theorem question (h : 2 ≤ k) (n : Nat) {f : Nat → Tree Nat}
    (d : ∀ x, Normal k (context k) (state p ((n,x)::L)) (f x)) :
    Normal k (context k) (state p L) (.node f) := by
  apply Normal.ctrL
  apply Normal.andL1 (Cursor.parts h).2
  apply Normal.allL (natOK h) (Cursor.parts h).1 (witnessOK h n)
  rw [Cursor.instanceAt]
  apply Normal.exLOmega (Cursor.cellOK h n) (canAsk h L p)
  intro x
  rw [Cursor.instantiateAt]
  exact Normal.swap (d x)

end Dialogue

end StockSponsor.Live.WOEditor
