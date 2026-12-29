import OperationalController.Physical.InventoryRetirement
section

/-!
**Search terms** · all cuts of all jobs in one physical ledger |
birth and retirement bijection including administrative births |
no reuse across equal jobs | discharge at the actual selected edit

A position consists of a physical row and a local cut occurrence in
that row. Several occurrences may retire there. The fee is charged
once for the command, irrespective of the size of that set.
-/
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
variable {b : Block k} {L M N : List (Block k)} {E F : List (Event k)}
    {e : Event k} {y : Move k} {h : Phase}
open Inventory (Charge Token pay noReuse every onto)

structure Ticket (k : Nat) where
  prior : List (Block k)
  block : Block k
  tail : List (Block k)
  birth : Inventory.Slot

def Ticket.IssuedAt (u : Ticket k) (i : Input k) (o : Stream) :=
  schedule i o = u.prior ++ u.block::u.tail ∧
    u.birth ∈ Inventory.entries (Input.Board.first u.block.job).view u.block.moves

def Ticket.row (u : Ticket k) (i : Input k) (o : Stream) : Inventory.Slot :=
  let p := pay u.block.moves u.birth
  (index i o u.prior.length + p.1,p.2)

def Loss (i : Input k) (o : Stream) (d : Inventory.Slot) :=
  ∃ h y, ((compile i).actions o)[d.1]? = some (.edit h y) ∧ Charge y d.2

variable {u u' : Ticket k} {d₀ : Inventory.Slot}

theorem Ticket.collected (a : u.IssuedAt i o) :
    ∃ y q, ((compile i).log o)[(u.row i o).1]? = some q ∧
      Physical u.block.phase y q ∧ Charge y (u.row i o).2 := by
  obtain ⟨y,m,z⟩ := every u.block.ordinary (Printed.clear _) a.2
  obtain ⟨q,h,r⟩ := placedAt a.1 m
  exact ⟨y,q,h,r,z⟩

theorem Ticket.matches (a : u.IssuedAt i o) : Loss i o (u.row i o) := by
  obtain ⟨y,q,h,r,z⟩ := collected a
  refine ⟨u.block.phase,y,?_,z⟩
  rw [actions,List.getElem?_map,h]
  exact congrArg some r.edit

theorem Ticket.only (a : u.IssuedAt i o) (c : u'.IssuedAt i o)
    (e : u.row i o = u'.row i o) : u = u' := by
  obtain ⟨M,b,N,p⟩ := u
  obtain ⟨M',b',N',p'⟩ := u'
  obtain ⟨g,l⟩ := a
  obtain ⟨g',r⟩ := c
  obtain ⟨_,m,_⟩ := every b.ordinary (Printed.clear _) l
  obtain ⟨_,m',_⟩ := every b'.ordinary (Printed.clear _) r
  obtain ⟨d,_⟩ := List.getElem?_eq_some_iff.mp m
  obtain ⟨d',_⟩ := List.getElem?_eq_some_iff.mp m'
  obtain ⟨c,v⟩ := Prod.mk.inj e
  obtain ⟨rfl,rfl,rfl,t⟩ := uniqueIndex g g' d d' c
  have eq : p = p' := noReuse b.ordinary (Printed.clear _) l r (Prod.ext t v)
  cases eq
  rfl

theorem ledger (i : Input k) (o : Stream) (d : Inventory.Slot) :
    Loss i o d ↔ ∃ u : Ticket k, u.IssuedAt i o ∧ u.row i o = d ∧
      ∀ w : Ticket k, w.IssuedAt i o → w.row i o = d → w = u := by
  constructor
  · rintro ⟨h,y,a,q⟩
    obtain ⟨M,b,N,j,e,_,f,r⟩ := (layout i o).decompose a
    obtain ⟨p,l,m⟩ := onto b.ordinary (Printed.clear _) f q
    let u : Ticket k := ⟨M,b,N,p⟩
    have g : u.IssuedAt i o := ⟨e,l⟩
    have v : u.row i o = d := by
      change (index i o M.length + (pay b.moves p).1,(pay b.moves p).2) = d
      rw [m]
      exact Prod.ext r.symm rfl
    exact ⟨u,g,v,fun w c z => Ticket.only c g (z.trans v.symm)⟩
  rintro ⟨u,a,rfl,_⟩
  exact Ticket.matches a

#print axioms Ticket.collected
#print axioms Ticket.matches
#print axioms Ticket.only
#print axioms ledger
end Auto
end StockSponsor.Live.Gentzen.Bare

end
