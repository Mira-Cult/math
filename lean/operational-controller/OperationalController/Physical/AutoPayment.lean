import OperationalController.Physical.AccountRelay
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen.Bare
open RichGentzen Signed
open StockLogicalBase (embed)
open RichGentzen.Internal (CutTree)
open Printed (press cuts)
open Shift (reserve)
open Online
open Aperture WOEditor
open Descent (Stream)
open WOEditor.Direct (Source)
open Graded.Wide (literalOrder literalSpec)
open Levels.Widths (widths)
variable {k n m j x : Nat} {i d : Input k} {t z : CutTree} {v : Window i}
    {a : Mark (k-2)} {o : Stream} {s : Source k} {B : Type}
namespace Auto
open Account (credits charges Flow Valid)
variable {p : Auto k} {R P : List (Account.Record k)} {r : Receipt v.job.1}


theorem ordinaryCore (i : Input k) (o : Stream) :
    let p := localOnly i
    p.code.result o = (i.result,none) ∧ p.code.reads = .leaf ∧
    p.actions o = Dock.mainLog (Carry.start (reserve i)) i ∧
    p.code.terminal o = Mark.top _ 0 := by
  have h := unroll i
  refine ⟨h.result o,h.reads,?_,h.terminal_eq o⟩
  rw [actions,log,h.actions,Script.history,List.map_nil,List.append_nil]
def policy (i : Input k) :=
  match Window.select i with
  | none => Strategy.fixed i
  | some v => Strategy.revised v

theorem ordinaryCost (i : Input k) (o : Stream) :
    let p := localOnly i
    charges (p.log o) = i.balance ∧
    (p.log o).length = i.visits + 2 ∧
    Flow (Strategy.fixed i) none (p.log o) none ∧ p.code.Every Event.Billed := by
  have r := (ordinaryCore i o).2.2.1
  have h : Chain.charge (Plan.start i).moves = i.balance := (Plan.start _).receipt.2.1.symm
  refine ⟨?_,?_,Account.suffix (Strategy.fixed i) o .zero _ _ none,
    Dock.invoice i .zero (u:=Carry.start (reserve i)) rfl _ none⟩
  · change Event.bill ((localOnly i).actions o) = _
    rw [r,Dock.mainLog,Event.cons,Event.append,(Event.moves ..).1,h]
    exact Nat.zero_add _
  · have u := congrArg List.length r
    rw [actions,List.length_map,Dock.mainLog,List.length_cons,List.length_append,
      List.length_map,Plan.size] at u
    exact u

theorem accountAll (i : Input k) (o : Stream) :
    Flow (policy i) none ((compile i).log o) none ∧ (∀ e ∈ (compile i).log o, Event.Billed e) := by
  rw [policy,compile]
  cases Window.select i with
  | none => exact ⟨(ordinaryCost i o).2.2.1,(ordinaryCost i o).2.2.2.mem o⟩
  | some v => exact ⟨Account.ledger _ v o,(Strategy.revised v).billedAll v o⟩

theorem interval (e : (compile i).log o = R ++ P) :
    ∃ u, Flow (policy i) none R u ∧ Flow (policy i) u P none ∧
      credits R = Account.credit u + charges R ∧ Account.credit u + credits P = charges P := by
  have b := (accountAll i o).1
  rw [e] at b
  simpa only [Account.credit,Nat.zero_add] using b.cut

theorem pays (i : Input k) (o : Stream) :
    credits ((compile i).log o) = charges ((compile i).log o) ∧
    Script.Paid o (compile i).initial ((compile i).log o) ((compile i).code.terminal o) ∧
    ∀ b ∈ (compile i).log o, Valid (policy i) b ∧ Event.Billed b := by
  obtain ⟨h,e⟩ := accountAll i o
  exact ⟨Nat.add_left_cancel (n:=0) h.conservation,Script.paid ..,
    fun b m => ⟨h.valid m,e b m⟩⟩

theorem directStatement (e : Window.select i = none) (o : Stream) :
    let p := compile i
    p.code.result o = (i.result,none) ∧ p.code.reads = .leaf ∧
      charges (p.log o) = i.balance ∧ (p.log o).length = i.visits + 2 := by
  rw [dormant e]
  exact ⟨(ordinaryCore i o).1,(ordinaryCore i o).2.1,(ordinaryCost i o).1,(ordinaryCost i o).2.1⟩

#print axioms ordinaryCost
#print axioms accountAll
#print axioms interval
#print axioms pays
#print axioms directStatement
end Auto
end StockSponsor.Live.Gentzen.Bare
