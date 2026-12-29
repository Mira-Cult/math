import OperationalCommon.WOValidity.StockSponsorLiveWOValidity


/-!
**Search terms** · single arbitrary-address read, uniform failure triple,
extraction from all focused proofs. Left formulas supply one
oracle cell on each use of the numeral rule.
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


def Solved (p : PR 2) (U : Rounds.InputSet) :=
  ∃ n x y, ∀ g, U g → g n = x ∧ g (n+1) = y ∧ test p y x ≠ 1

def cell (U : Rounds.InputSet) (n x : Nat) : Rounds.InputSet := fun g => U g ∧ g n = x

def Reads (p : PR 2) (U : Rounds.InputSet) : Tree Nat → Prop
  | .leaf => Solved p U
  | .node f => ∃ n, ∀ x, Reads p (cell U n x) (f x)

theorem Solved.weaken (h : Solved p U) (e : ∀ g, V g → U g) : Solved p V := by
  obtain ⟨n,x,y,d⟩ := h
  exact ⟨n,x,y,fun g a => d g (e g a)⟩

theorem Solved.reads (h : Solved p U) (t : Tree Nat) : Reads p U t := by
  induction t generalizing U with
  | leaf => exact h
  | node f ih => exact ⟨0,fun n => ih n (h.weaken fun _ g => g.1)⟩

theorem Reads.wins (e : Reads p U t) : Rounds.Wins (test p) U t := by
  induction t generalizing U with
  | leaf =>
    obtain ⟨n,x,y,h⟩ := e
    refine ⟨n,fun g a => ?_⟩
    obtain ⟨d,u,b⟩ := h g a
    rwa [u,d]
  | node f ih =>
    obtain ⟨n,h⟩ := e
    refine ⟨n+1,fun g _ => ⟨g n,Rounds.restrict (ih _ (h (g n))) ?_⟩⟩
    exact fun _ a => ⟨a.1,(a.2 n (Nat.lt_succ_self _)).symm⟩

def entries (g : Oracle) (z : Nat) := ∃ j, z = Formula.pair j (g j)
def world (g : Oracle) := Model.bind Model.initial .real (entries g)

theorem item {g : Oracle} {i x : Nat} (a : entries g (Formula.pair i x)) : g i = x := by
  obtain ⟨j,e⟩ := a
  obtain ⟨rfl,h⟩ := Formula.pairInj e
  exact h.symm

theorem packetHolds (g : Oracle) : holds (world g) packet := by
  change Formula.Total (entries g)
  exact ⟨fun i => ⟨g i,i,rfl⟩,fun _ _ _ a => (item a.1).symm.trans (item a.2)⟩

def address (w : NumTm) := Formula.num (fun _ => 0) w

def member : Fm → Bool
  | .mem _ _ _ => true
  | _ => false

inductive Port : Fm → Prop where
  | start : Port packet
  | total : Port (.all .nat graphBody)
  | ask {a : Fm} (n : Nat) : member a = true →
      (∀ g, holds (Model.bind (world g) .nat (g n)) a) → Port (.ex .nat a)
  | entry {a : Fm} : member a = true → Port a

theorem port (w : NumTm) : Port (graphBody.subst .nat 0 (.num w)) := by
  apply Port.ask (address w) rfl
  intro g
  let ρ := Model.bind (world g) .nat (g (address w))
  change holds ρ ((Bridge.graph (.var 1) (.var 0)).subst .nat 1 (.num (w.lift 0)))
  rw [substFm ρ .nat 1 _ (.num (w.lift 0)) rfl]
  change entries g (Formula.pair (Formula.num (ρ .nat) (w.lift 0)) (g (address w)))
  rw [show Formula.num (ρ .nat) (w.lift 0) = address w from Model.numLift _ _ _ _]
  exact ⟨_,rfl⟩

end Dialogue

end StockSponsor.Live.WOEditor
