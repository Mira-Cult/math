import OperationalController.Physical.DockMachine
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

structure Auto (k : Nat) where
  initial : Mark (k-2)
  code : Bare.Program k Output initial

namespace Auto

def localOnly (i : Input k) : Auto k :=
  ⟨_,Dock.suffix i .zero (Carry.start (reserve i)) i none⟩

def interactive (v : Window i) : Auto k :=
  ⟨_,(Strategy.revised v).machine v⟩

def compile (i : Input k) :=
  match Window.select i with
  | none => localOnly i
  | some v => interactive v

def load (k : Nat) (z : StockTheoryLeafEnvelope.Root) := (Input.parse k z).map compile

theorem loaded {z : StockTheoryLeafEnvelope.Root} {p : Auto k} :
    load k z = some p ↔ ∃ i : Input k, i.root = z ∧ compile i = p := by
  rw [load,Option.map_eq_some_iff]
  constructor
  · rintro ⟨i,a,e⟩
    exact ⟨i,Input.origin a,e⟩
  rintro ⟨i,rfl,rfl⟩
  exact ⟨_,Input.parsed i,rfl⟩

theorem selected (h : Window.select i = some v) : compile i = interactive v := by
  rw [compile,h]

theorem dormant (h : Window.select i = none) : compile i = localOnly i := by
  rw [compile,h]

def log (p : Auto k) (o : Stream) := p.code.history o
def actions (p : Auto k) (o : Stream) := (p.log o).map Entry.action

theorem unroll (i : Input k) :
    Script.Front (localOnly i).code (Dock.mainLog (Carry.start (reserve i)) i)
      (.stop (m:=Mark.top _ 0) (i.result,none)) :=
  Dock.suffixLog i .zero _ _ none

#print axioms load
#print axioms loaded
#print axioms unroll
end Auto
end StockSponsor.Live.Gentzen.Bare

namespace StockSponsor.Live.Gentzen.Bare
open RichGentzen Signed
open RichGentzen.Internal (CutTree)
open Printed (press cuts)
open StockLogicalBase (embed)
open Shift (reserve)
open Online
open Aperture.Descent (Stream)
variable {k n : Nat} {i d : Input k} {o : Stream}
namespace Strategy
variable (f : Strategy i) {v : Window d} {r : Receipt v.job.1}

theorem billedAll (v : Window d) (o : Stream) :
    ∀ e ∈ (f.machine v).history o, Event.Billed e := by
  obtain ⟨n,r,a⟩ := v.execute o
  rw [(f.assembled a).1]
  intro e h
  rcases List.mem_append.mp h with l | l
  · exact (f.relayBills v.pilotRoom [] (u:=Carry.start (reserve i)) rfl).mem o _ l
  · exact (Dock.invoice i _ (f.saved r.tape).2 _ _).mem o _ l

#print axioms billedAll
end Strategy

namespace Auto

theorem physicalPaid (i : Input k) (o : Stream) :
    Script.Paid o (compile i).initial ((compile i).log o) ((compile i).code.terminal o) ∧
    ∀ e ∈ (compile i).log o, Event.Billed e := by
  refine ⟨Script.paid ..,?_⟩
  rw [compile]
  cases Window.select i with
  | none => exact (Dock.invoice i .zero (u:=Carry.start (reserve i)) rfl _ none).mem o
  | some v => exact (Strategy.revised v).billedAll v o

#print axioms physicalPaid
end Auto
end StockSponsor.Live.Gentzen.Bare
