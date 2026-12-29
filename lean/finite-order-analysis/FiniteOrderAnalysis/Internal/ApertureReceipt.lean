import FiniteOrderAnalysis.Internal.ApertureStrategy
import FiniteOrderAnalysis.Internal.ApertureTheorem

/-! Identify the abstract optimal services with the literal first-failure
receipt and bit on a single, possibly cyclic, oracle. -/
namespace Aperture.Addressed
open Descent Batch

variable (C : Codec) (F : Oracle)

def address : Nat → Nat
  | 0 => 0
  | i+1 => F (address i) + 1

def reply (i : Nat) := F (address F i)
def value (i : Nat) := C.fst (reply F i)

theorem hasFailure (E : Order) (g : Stream) : ∃ m, First E g m := by
  suffices ∀ x, ∀ f : Stream, f 0 = x → ∃ m, First E f m from this _ g rfl
  intro x
  induction x using E.wf.induction with
  | h x ih =>
    intro f e
    subst x
    by_cases one : E.lt (f 1) (f 0)
    · obtain ⟨m,ok,fail⟩ := ih _ one (tail f) rfl
      refine ⟨m+1,?_,fail⟩
      intro i hi
      cases i with
      | zero => exact one
      | succ i => exact ok i (by omega)
    · exact ⟨0,fun _ h => by omega,one⟩

theorem uniqueFailure {E : Order} {g : Stream} {m n}
    (a : First E g m) (b : First E g n) : m = n := by
  have left : ¬m < n := fun lt => a.2 (b.1 m lt)
  have right : ¬n < m := fun lt => b.2 (a.1 n lt)
  omega

theorem distinctThroughFailure {E : Order} {m : Nat} (h : First E (value C F) m)
    (i j : Nat) (lt : i < j) (le : j ≤ m+1) : address F i ≠ address F j := by
  have down (a b : Nat) (ab : a < b) (bm : b ≤ m) :
      E.lt (value C F b) (value C F a) := by
    induction b with
    | zero => omega
    | succ b ih =>
      have e := h.1 b (by omega)
      by_cases eq : a = b
      · exact eq.symm ▸ e
      · exact E.trans e (ih (by omega) (by omega))
  cases j with
  | zero => omega
  | succ j =>
    cases i with
    | zero => simp [address]
    | succ i =>
      intro e
      have same : value C F i = value C F j := congrArg C.fst (Nat.succ.inj e)
      have l := down i j (by omega) (by omega)
      rw [same] at l
      exact E.irrefl _ l

theorem failedOutput (E : Order) (out : Output) {m} (first : First E (value C F) m) :
    path C out (descent E) 0 0 F = out (reply F m + 1) (reply F (m+1)) := by
  have rest (n i : Nat) (hi : i+n = m) (s : Nat) :
      path C out (check E (value C F i)) (address F (i+1)) s F =
        out (reply F m + 1) (reply F (m+1)) := by
    induction n generalizing i s with
    | zero =>
      have : i = m := by omega
      subst i
      rw [checkEq,path]
      change path C out (if E.lt (value C F (m+1)) (value C F m) then _ else _) _ _ F = _
      rw [ite_eq_right first.2]
      rfl
    | succ n ih =>
      rw [checkEq,path]
      change path C out (if E.lt (value C F (i+1)) (value C F i) then _ else _) _ _ F = _
      rw [ite_eq_left (first.1 i (by omega))]
      exact ih (i+1) (by omega) _
  exact rest m 0 (by omega) (out 0 (reply F 0))

theorem literal (E : Order) :
    ∃ m, First E (value C F) m ∧
      path C (receipt C) (descent E) 0 0 F = C.pair (reply F m + 1) (reply F (m+1)) + 1 ∧
      path C (bit C) (descent E) 0 0 F = C.snd (reply F (m+1)) % 2 := by
  obtain ⟨m,h⟩ := hasFailure E (value C F)
  exact ⟨m,h,failedOutput C F E _ h,failedOutput C F E _ h⟩

#print axioms literal
#print axioms distinctThroughFailure

open Bridge Tree

-- The witness above each finite Q is a compiled term from one checked
-- proof. Its adaptive optimum concerns the task on a single oracle.
theorem cofinalCompiled {s : Stages Formula.formula} (gen : KB.Generated Formula.formula)
    (A : Typed s diagonal) (full : Bool) (d : Nat) :
    ∃ i : StrictInput,
      let E := i.exampleOf.order
      let t := descent E
      let q := A.observe (A.compile (s.seed i.toInput))
      Earlier (Q full d) t ∧ t ≼ cap (s.index i.toInput) false ∧
      q = service diagonal (bit diagonal) t 0 0 ∧
      Strategy.Exact (task q) t ∧
      ∀ f, ∃ m, First E (value diagonal f) m ∧
        task q f = diagonal.snd (reply f (m+1)) % 2 := by
  obtain ⟨i,h⟩ := (strictCofinality s gen full _).mp (strictLimit full d).2
  refine ⟨i,h,cofinal s i.exampleOf,?_⟩
  have e := (A.handlers (s.seed i.toInput)).exactQuery
  have same : s.observe (s.seed i.toInput) = descent i.exampleOf.order :=
    s.readerExact i.exampleOf
  rw [same] at e
  refine ⟨e,?_⟩
  rw [e,implements]
  refine ⟨Strategy.exactService (bitSep _) _,?_⟩
  intro f
  obtain ⟨m,first,_,out⟩ := literal diagonal f i.exampleOf.order
  exact ⟨m,first,out⟩

#print axioms cofinalCompiled
end Aperture.Addressed
