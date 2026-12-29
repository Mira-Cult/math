import OperationalCommon.WOSharp.StockSponsorLiveWOSharp
import FiniteOrderAnalysis.Internal.ApertureStrategy


/-!
**Search terms** · deterministic adaptive strategies, true minimum task
threshold in finite-batch rounds, arbitrary failed-edge problem. The
query tree gives the upper solver. Lower bounds impose no computability
restriction on each round.
-/
namespace StockSponsor.Live.WOEditor
open Z3Source Aperture
open Aperture.Bridge (PR test)

namespace Rounds
open Batch Addressed Tree Tier.Source

def reader : Tree Nat → Nat → Query
  | .leaf, m => .answer (m-2)
  | .node r, m => .read m (fun n => reader (r n) (m+1))

theorem projectReader (u : Tree Nat) (m : Nat) : project (reader u m) = u := by
  induction u generalizing m with
  | leaf => rfl
  | node r ih =>
    rw [reader,project]
    exact congrArg Tree.node (funext fun n => ih n _)

theorem returns (u : Tree Nat) (g : Oracle) (m : Nat) :
    task (reader u m) g = m + Descent.reads u (fun j => g (m+j)) - 2 := by
  induction u generalizing m with
  | leaf => rfl
  | node r ih =>
    have z : Descent.tail (fun j => g (m+j)) = fun j => g (m+1+j) := by
      funext j
      simp only [Descent.tail,show m+1+j = m+(j+1) by omega]
    rw [reader,task,ih,Descent.reads,z]
    simp only [Nat.add_zero]
    omega

def Sound (p : PR 2) (f : Batch.Task) :=
  ∀ r : Oracle, test p (r (f r + 1)) (r (f r)) ≠ 1

def Hard (p : PR 2) (t : Tree Nat) :=
  ∀ (M : Strategy) (f : Batch.Task) (_ : Sound p f) (h : M.Correct f),
    ¬ M.rounds M.init (M.accessible h) ≼ t

theorem Forces.hard {p t} (a : Forces p t) : Hard p t := by
  intro M f u h
  apply a
  have s := M.solved M.init (M.accessible h) (goal := f) (fun g _ => h g)
  exact restrict (batch u s) (fun _ _ _ m => by cases m)

theorem efficient {k} (i : Target.Input k) :
    ∃ M : Strategy, ∃ f : Batch.Task, Sound i.code f ∧ ∃ h : M.Correct f,
      M.rounds M.init (M.accessible h) ≼ Target.tree i false := by
  let q := reader (Target.tree i false) 0
  refine ⟨Strategy.evaluator q,task q,?_,Strategy.evaluatorCorrect q,?_⟩
  · intro r
    obtain ⟨n,a,b⟩ := Target.first i r
    have z : task q r = n := by
      unfold q
      rw [returns]
      simp only [Nat.zero_add,b,Nat.add_sub_cancel]
    rw [z]
    exact a.2
  · simpa only [q,projectReader] using Strategy.evaluatorBound q

theorem exactHard {k} (g : 2 ≤ k) (t : Tree Nat) (full : Bool) :
    Earlier t (Levels.level k full) ↔ ∃ i : Target.Input k, Hard i.code t := by
  constructor
  · intro h
    obtain ⟨i,a⟩ := (demands g t full).mp h
    exact ⟨i,a.hard⟩
  · rintro ⟨i,a⟩ r
    obtain ⟨M,f,v,h,w⟩ := efficient i
    exact a M f v h (Tree.trans w (Tree.trans (bounded g i false full).le r))

theorem omegaHard (t : Tree Nat) (full : Bool) :
    Earlier t (Levels.horizon full) ↔ ∃ k, 2 ≤ k ∧ ∃ i : Target.Input k, Hard i.code t := by
  constructor
  · intro h
    obtain ⟨k,g,i,a⟩ := (union t full).mp h
    exact ⟨k,g,i,a.hard⟩
  · rintro ⟨k,g,a⟩ r
    exact (exactHard g t full).mpr a (Tree.trans (inside k full) r)

#print axioms exactHard
#print axioms omegaHard

end Rounds

end StockSponsor.Live.WOEditor
