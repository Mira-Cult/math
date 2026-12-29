import OperationalCommon.WORounds.StockSponsorLiveWORounds


/-!
**Search terms** · random access round lower bound, interval of siblings, finite
batch adversary, forced work even for any adjacent failure witness.
Each branch may jump past all the unqueried graph positions in a batch.
-/
namespace StockSponsor.Live.WOEditor
open Z3Source Aperture
open Aperture.Bridge (PR test)

namespace Rounds

open Tree
open Batch (Oracle)

/-- For each internal node we may choose an increasing sequence of
strict predecessors supporting all its child shapes. -/
def Fan (e : Failure.Test) : Tree Nat → Nat → Prop
  | .leaf, _ => True
  | .node f, x => ∃ c : Nat → Nat,
      (∀ j, e (c j) x = 1) ∧ (∀ j, e (c j) (c (j+1)) = 1) ∧ ∀ i, Fan e (f i) (c i)

def Chain (e : Failure.Test) (m : Nat) (a : Oracle) :=
  ∀ j, j+1 < m → e (a (j+1)) (a j) = 1

/-- A still descending prefix inside the current information set.
The initial bound x is virtual when the prefix is empty. -/
def Reserve (e : Failure.Test) (U : InputSet) (x : Nat) :=
  ∃ (m : Nat) (a : Oracle), (∀ g, Same m a g → U g) ∧
    Chain e m a ∧ (0 < m → a (m-1) = x)

variable {A : Type} {e : Failure.Test} {U : InputSet} {x : Nat}
  {s : Tree Nat} {t : Tree A}

/-- Choose any child i, even if the next round requests a million cells.
Fill down to it from larger siblings, leaving the entire subtree of i
available. The adversary reveals no information outside that prefix. -/
theorem span (z : Reserve e U x) (c : Nat → Nat) (h : ∀ j, e (c j) x = 1)
    (d : ∀ j, e (c j) (c (j+1)) = 1) (i N : Nat) :
    ∃ g, U g ∧ Chain e (N+1) g ∧ Reserve e (fun r => U r ∧ Same N g r) (c i) := by
  obtain ⟨m,a,u,down,last⟩ := z
  let g : Oracle := fun j => if j < m then a j else c (i+(m+N-j))
  have left (j) (hj : j < m) : g j = a j := ite_eq_left hj
  have right (j) (hj : m ≤ j) : g j = c (i+(m+N-j)) := ite_eq_right (Nat.not_lt.mpr hj)
  have full : Chain e (m+N+1) g := by
    intro j hj
    by_cases b : j+1 < m
    · rw [left _ b,left _ (by omega)]
      exact down j b
    rw [right _ (by omega)]
    by_cases l : j < m
    · rw [left _ l,show j=m-1 by omega,last (by omega)]
      exact h _
    rw [right _ (by omega),show i+(m+N-j) = i+(m+N-(j+1))+1 by omega]
    exact d _
  have keep (r : Oracle) (q : Same (m+N+1) g r) : U r := by
    apply u
    intro j hj
    exact (left _ hj).symm.trans (q _ (by omega))
  refine ⟨g,keep _ (fun _ _ => rfl),fun j hj => full j (by omega),
    m+N+1,g,?_,full,?_⟩
  · exact fun r q => ⟨keep r q,fun j hj => q j (by omega)⟩
  · intro _
    rw [right _ (by omega),show m+N-(m+N+1-1) = 0 by omega,Nat.add_zero]

theorem lower (f : Fan e s x) (z : Reserve e U x) (w : Wins e U t) : s ≼ t := by
  induction s generalizing U x t with
  | leaf => cases t <;> trivial
  | node r ih =>
    obtain ⟨c,h,d,b⟩ := f
    cases t with
    | leaf =>
      obtain ⟨n,ok⟩ := w
      obtain ⟨g,u,down,_⟩ := span z c h d 0 (n+1)
      exact False.elim (ok g u (down n (by omega)))
    | node q =>
      obtain ⟨N,a⟩ := w
      intro i
      obtain ⟨g,u,_,left⟩ := span z c h d i N
      obtain ⟨j,p⟩ := a g u
      exact ⟨j,ih i (b i) left p⟩

theorem necessary (f : Fan e s x) (w : Wins e (fun _ => True) t) : s ≼ t :=
  lower f ⟨0,fun _ => 0,fun _ _ => trivial,fun _ h => False.elim (by omega),
    fun h => False.elim (by omega)⟩ w

end Rounds

end StockSponsor.Live.WOEditor
