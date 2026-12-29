import GradedClocks.Internal.AperturePrefix
import GradedClocks.Internal.ApertureTierFailure
import GradedClocks.Internal.ApertureBridge
import GradedClocks.Internal.AperturePrimitive
import GradedClocks.Internal.ApertureBatch
import GradedClocks.Internal.AperturePointers
import GradedClocks.Internal.AperturePR
import GradedClocks.Internal.ApertureWord
import GradedClocks.Internal.ApertureKBAdapter
import GradedClocks.Internal.ApertureKB


/-!
**Search terms** · finite batches, arbitrary random access, prefix rounds, any
failed comparison. Covers a larger class than deterministic strategies.
A child need only be available for every observed finite prefix.
The leaf's index need not be first, or even in the observed prefix.
-/
namespace StockSponsor.Live.WOEditor
open Z3Source Aperture
open Aperture.Bridge (PR test)

namespace Rounds

open Batch (Oracle Agrees Solves Task History extend)
open Descent (reads)
open Tree

abbrev InputSet := Oracle → Prop

def Same (m : Nat) (f g : Oracle) := ∀ j, j < m → f j = g j

def Wins {A : Type} (e : Failure.Test) : InputSet → Tree A → Prop
  | U, .leaf => ∃ n, ∀ g, U g → e (g (n+1)) (g n) ≠ 1
  | U, .node r => ∃ N, ∀ g, U g → ∃ a, Wins e (fun h => U h ∧ Same N g h) (r a)

variable {A : Type} {e : Failure.Test} {U V : InputSet} {t : Tree A}

theorem restrict (w : Wins e U t) (v : ∀ g, V g → U g) : Wins e V t := by
  induction t generalizing U V with
  | leaf =>
    obtain ⟨n,h⟩ := w
    exact ⟨n,fun g q => h g (v _ q)⟩
  | node r ih =>
    obtain ⟨N,h⟩ := w
    refine ⟨N,?_⟩
    intro g q
    obtain ⟨a,z⟩ := h g (v _ q)
    exact ⟨a,ih a z fun d b => ⟨v d b.1,b.2⟩⟩

theorem finite (P : History) : ∃ n : Nat, ∀ j ∈ P, j < n := by
  induction P with
  | nil => exact ⟨0,by simp⟩
  | cons i P ih =>
    obtain ⟨n,h⟩ := ih
    refine ⟨n+i+1,?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · omega
    · have := h j hj
      omega

/-- Ordinary finite nonadaptive batches, with separate adaptive rounds. -/
theorem batch {task : Batch.Task} (ok : ∀ g : Oracle, e (g (task g+1)) (g (task g)) ≠ 1)
    {P : History} {f : Oracle} {s : Tree Oracle} (h : Solves task P f s) :
    Wins e (Agrees P f) s := by
  induction h with
  | done v hv =>
    exact ⟨v,fun g q => by simpa only [hv g q] using ok g⟩
  | @round P f B next _ _ ih =>
    obtain ⟨N,l⟩ := finite B
    refine ⟨N,?_⟩
    intro g _
    refine ⟨g,restrict (ih g) ?_⟩
    intro r b j m
    by_cases a : j ∈ P
    · simp only [extend,ite_eq_left a]
      exact b.1 j a
    · have c := (List.mem_append.mp m).resolve_right a
      simp only [extend,ite_eq_right a]
      exact b.2 j (l j c)

/-- The actual first-failure reader solves this weaker task. -/
theorem prefixRead {u : Tree Nat} (m : Nat)
    (ok : ∀ g, U g → ∃ n, Failure.Bad e g n ∧
      m + reads u (fun j => g (m+j)) = n+2) : Wins e U u := by
  induction u generalizing U m with
  | leaf =>
    refine ⟨m-2,?_⟩
    intro g q
    obtain ⟨n,a,b⟩ := ok g q
    rw [reads] at b
    rw [show m-2=n by omega]
    exact a.2
  | node r ih =>
    refine ⟨m+1,?_⟩
    intro g _
    refine ⟨g m,ih _ (m+1) ?_⟩
    intro h b
    obtain ⟨n,q,v⟩ := ok h b.1
    refine ⟨n,q,?_⟩
    rw [reads] at v
    have z : Descent.tail (fun j => h (m+j)) = fun j => h (m+1+j) := by
      funext j
      simp only [Descent.tail,show m+1+j = m+(j+1) by omega]
    rw [z] at v
    simp only [Nat.add_zero] at v
    rw [b.2 m (Nat.lt_succ_self _)]
    omega

theorem exactWins {u : Tree Nat} (h : Failure.Exact e u) :
    Wins e (fun _ => True) u := by
  apply prefixRead 0
  intro g _
  simpa only [Nat.zero_add] using h g

end Rounds

end StockSponsor.Live.WOEditor
