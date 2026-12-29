import OperationalController.Physical.AutoPayment
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen.Bare
open RichGentzen Signed
open StockLogicalBase (embed embed_check)
open RichGentzen.Internal (CutTree)
open Printed (press cuts)
variable {k n m j x : Nat} {i : Input k} {t u : CutTree} {C D : Br}
open Shift (reserve)
open Online
variable {w : List Nat}
open Aperture.Descent (Stream)
open Aperture.Graded (prefixOf)
variable {a b : Mark (k-2)} {o : Stream} {A : Type} {d : Input k} {v : Window d}
  {r : Receipt v.job.1}

namespace Strategy
variable (f : Strategy i)

theorem blockBill (w : List Nat) (x : Nat) :
    Event.bill (f.block w x) = (f.pick w x).fee ∧
    (f.block w x).length = (f.pick w x).run.moves.length + 1 ∧
    (f.block w x).filterMap Event.motor = [] := by
  rw [block,Event.append,(Event.moves ..).1,(f.launched ..).2.2,List.length_append,
    List.length_map,List.filterMap_append,(Event.moves ..).2]
  exact ⟨Nat.add_zero _,by rw [round,List.length_map]; rfl,rfl⟩

def sum (g : Task i → Nat) : List Nat → Nat
  | [] => 0
  | x::w => sum g w + g (f.pick w x)

def visits := f.sum (fun t => t.run.moves.length)
def fees := f.sum Task.fee

theorem bill (l : Controller.Log k) (w : List Nat) :
    let q := tape l ++ w
    f.fees w + Event.bill (f.expand l w) = f.fees q ∧
    f.visits w + w.length + (f.expand l w).length = l.length + f.visits q + q.length ∧
    (f.expand l w).filterMap Event.motor = l.map Entry.action := by
  induction l generalizing w with
  | nil => exact ⟨rfl,by simp [expand,tape,Gentzen.replies],rfl⟩
  | cons e l ih =>
    obtain ⟨m,e,_|⟨j,x⟩,b⟩ := e
    · obtain ⟨c,h,d⟩ := ih w
      exact ⟨(congrArg (f.fees w + ·) (Nat.zero_add _)).trans c, by
        change f.visits w + w.length + ((f.expand l w).length+1) = (l.length+1) +
          f.visits (tape l ++ w) + (tape l ++ w).length
        omega, congrArg (List.cons e) d⟩
    dsimp only
    rw [tape_step,List.append_assoc,List.singleton_append,expand,Event.cons,Event.append,
      (f.blockBill ..).1,List.length_cons,List.length_append,(f.blockBill ..).2.1,
      List.filterMap_cons,List.filterMap_append,(f.blockBill ..).2.2]
    obtain ⟨c,h,d⟩ := ih (x::w)
    simp only [fees,visits,sum,List.length_cons,Event.fee,Event.motor,List.nil_append,d,
      List.map_cons] at *
    exact ⟨by omega,by omega,trivial⟩

#print axioms Plan.size
#print axioms blockBill
#print axioms bill
end Strategy
end StockSponsor.Live.Gentzen.Bare
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen.Bare
open RichGentzen Signed
open StockLogicalBase (embed embed_check)
open RichGentzen.Internal (CutTree)
open Printed (press cuts)
variable {k n m j x : Nat} {i : Input k} {t u : CutTree} {C D : Br}
open Shift (reserve)
open Online
variable {w : List Nat}
open Aperture.Descent (Stream)
open Aperture.Graded (prefixOf)
variable {a b : Mark (k-2)} {o : Stream} {A : Type} {d : Input k} {v : Window d}
  {r : Receipt v.job.1}
namespace Strategy
variable (f : Strategy i) {p : Script (k-2) (Op k) A a}

def code (v : Window d) (r : Receipt v.job.1) :=
  Forge.sheet (Dock.goal i v.job.1.code (f.archive r.tape)) (Dock.put i v.job.1.code (f.archive r.tape) (embed r.arithmetic.result))

def finishLog (v : Window d) (r : Receipt v.job.1) :=
  Dock.mainLog (f.archive r.tape) (v.slot.doneAt r) ++
  (Dock.arithLog i v.job.1.code (f.archive r.tape) r.arithmetic ++
    (Forge.trace k (f.code v r)).map Event.write)

def actualPublication (v : Window d) (r : Receipt v.job.1) :=
  press (Dock.goal i v.job.1.code (f.archive r.tape))
    (Dock.put i v.job.1.code (f.archive r.tape) (embed r.arithmetic.result))

theorem frontActual (v : Window d) (r : Receipt v.job.1) :
    Script.Front (Dock.suffix i v.job.1.code (f.archive r.tape) (v.slot.doneAt r) (some r.arithmetic))
      (f.finishLog v r) (.stop (m:=Forge.place _ 0) ((v.slot.doneAt r).result,some (f.actualPublication v r))) := by
  have c : cuts (Dock.put i v.job.1.code (f.archive r.tape) (embed r.arithmetic.result)) = 0 := by
    rw [Dock.count,Printed.clear,(f.saved r.tape).2]
  have h := (Forge.readout (Dock.goal i v.job.1.code (f.archive r.tape)) c).issued k (v.slot.doneAt r).result
  exact (Dock.suffixLog ..).join ((Dock.secondLog ..).join (h.relabeled Event.write))
def log (v : Window d) (o : Stream) := (f.machine v).history o
def actions (v : Window d) (o : Stream) := (f.log v o).map Entry.action

theorem executedActual (a : v.Executed o n r) :
    (f.machine v).result o = ((v.slot.doneAt r).result,some (f.actualPublication v r)) ∧
    (f.machine v).terminal o = Forge.place _ 0 ∧
    f.actions v o = f.expand (v.pilot.history o) [] ++ f.finishLog v r ∧
    (Gentzen.replies (f.log v o)).reverse = sample o (n+2) := by
  obtain ⟨l,h,y⟩ := f.assembled a
  obtain ⟨_,_,e,b⟩ := f.returned a
  have q := f.frontActual v r
  refine ⟨h.trans (q.result o),y.trans (q.terminal_eq o),?_,?_⟩
  · rw [actions,log,l,List.map_append,e,q.actions,Script.history,List.map_nil,List.append_nil]
  · rw [log,l,Gentzen.replies,List.filterMap_append]
    have u := q.replies_eq o
    rw [Gentzen.replies,Gentzen.replies,Script.history,List.filterMap_nil] at u
    rw [u,List.append_nil]
    exact b

#print axioms frontActual
#print axioms executedActual
end Strategy
end StockSponsor.Live.Gentzen.Bare
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen.Bare
open RichGentzen Signed
open StockLogicalBase (embed embed_check)
open RichGentzen.Internal (CutTree)
open Printed (press cuts)
variable {k n m j x : Nat} {i : Input k} {t u : CutTree} {C D : Br}
open Shift (reserve)
open Online
variable {w : List Nat}
open Aperture.Descent (Stream)
open Aperture.Graded (prefixOf)
variable {a b : Mark (k-2)} {o : Stream} {A : Type} {d : Input k} {v : Window d}
  {r : Receipt v.job.1}

namespace Event

theorem free (l : List (Forge.Event k)) :
    bill (l.map write) = 0 ∧ (l.map write).filterMap motor = [] := by
  induction l with
  | nil => exact ⟨rfl,rfl⟩
  | cons e l ih =>
    rw [List.map_cons,cons,show (write e).fee = 0 from rfl,ih.1]
    exact ⟨rfl,ih.2⟩

theorem board (p : Phase) (z : Zipper) (i : Input k) :
    let l := (Plan.start i).moves.map (fun a => Event.edit p (a.under z))
    bill l = i.balance ∧ l.length = i.visits ∧ l.filterMap motor = [] := by
  have h := moves p ((Plan.start i).moves.map (fun a => a.under z))
  rw [Chain.sameCost,List.map_map] at h
  exact ⟨h.1.trans (Plan.start i).receipt.2.1.symm,(List.length_map _).trans (Plan.size i),h.2⟩

end Event
namespace Strategy
variable (f : Strategy i)

theorem closingActual (_a : v.Executed o n r) :
    let j := v.slot.doneAt r
    let l := f.finishLog v r
    Event.bill l = j.balance + r.arithmetic.balance ∧
    l.length = j.visits + r.arithmetic.visits + 4 +
      (2*rules (f.actualPublication v r) + Forge.renamings (f.code v r) + 1) ∧
    l.filterMap Event.motor = [] := by
  have b := Event.board Phase.arithmetic
    (Dock.left i v.job.1.code (f.archive r.tape)) r.arithmetic
  have c : Forge.Builds (f.code v r) (f.actualPublication v r) := by
    apply Forge.readout
    rw [Dock.count,Printed.clear,(f.saved r.tape).2]
  dsimp only
  rw [finishLog,Dock.mainLog,Dock.arithLog]
  simp only [Event.append,Event.cons,Event.fee,Event.free,Event.moves,b.1,
    List.length_append,List.length_cons,List.length_nil,b.2.1,List.length_map,Plan.size,c.count,
    List.filterMap_append,List.filterMap_cons,List.filterMap_nil,
    List.append_nil,Event.motor,b.2.2]
  have e : Chain.charge (Plan.start (v.slot.doneAt r)).moves = (v.slot.doneAt r).balance :=
    (Plan.start _).receipt.2.1.symm
  rw [e]
  have z : Event.bill (k:=k) [] = 0 := rfl
  simp only [z,Nat.add_zero,Nat.zero_add]
  exact ⟨trivial,by omega,trivial⟩

theorem statementActual (a : v.Executed o n r) :
    let l := f.actions v o
    let j := v.slot.doneAt r
    Event.bill l = f.fees r.tape + (j.balance + r.arithmetic.balance) ∧
    (f.log v o).length =
      ((v.pilot.history o).length + f.visits r.tape + (n+2)) +
        (j.visits + r.arithmetic.visits + 4 +
          (2*rules (f.actualPublication v r) + Forge.renamings (f.code v r) + 1)) ∧
    l.filterMap Event.motor = (v.pilot.history o).map Entry.action := by
  have h := f.bill (v.pilot.history o) []
  dsimp only at h
  rw [content a,List.append_nil,show f.fees [] = 0 from rfl,show f.visits [] = 0 from rfl,
    (Assignment.pair a).2.2.1,List.length_nil,Nat.zero_add,Nat.zero_add] at h
  obtain ⟨e,u,b⟩ := f.closingActual a
  dsimp only
  rw [←List.length_map (f:=Entry.action) (as:=f.log v o)]
  change _ ∧ (f.actions v o).length = _ ∧ _
  rw [(f.executedActual a).2.2.1,Event.append,List.length_append,List.filterMap_append,h.1,h.2.1,
    h.2.2,e,u,b,List.append_nil]
  exact ⟨rfl,rfl,rfl⟩

#print axioms closingActual
#print axioms statementActual
end Strategy
end StockSponsor.Live.Gentzen.Bare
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

theorem activeStatementActual (e : Window.select i = some v) (b : v.Executed o n r) :
    let p := compile i
    let f := Strategy.revised v
    let j := v.slot.doneAt r
    charges (p.log o) = f.fees r.tape + (j.balance + r.arithmetic.balance) ∧
    (p.log o).length = ((v.pilot.history o).length + f.visits r.tape + (n+2)) +
      (j.visits + r.arithmetic.visits + 4 +
        (2 * rules (f.actualPublication v r) + Forge.renamings (f.code v r) + 1)) ∧
    (p.actions o).filterMap Event.motor = (v.pilot.history o).map Entry.action := by
  rw [selected e]
  exact (Strategy.revised v).statementActual b

#print axioms activeStatementActual
end Auto
end StockSponsor.Live.Gentzen.Bare
