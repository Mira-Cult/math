import OperationalController.Physical.AutoLayout
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen.Script
open Aperture.Descent (Stream)
variable {g : Nat} {E : Type} {o : Stream} {a b : Mark g} {l r : List (Entry g E)}
def destination (a : Mark g) : List (Entry g E) → Mark g
  | [] => a
  | e::l => destination e.dst l

theorem Paid.split (h : Paid o a (l++r) b) :
    Paid o a l (destination a l) ∧ Paid o (destination a l) r b := by
  induction l generalizing a with
  | nil => exact ⟨.nil _,h⟩
  | cons e l ih =>
    cases h with
    | cons i j g f u =>
      obtain ⟨p,q⟩ := ih u
      exact ⟨.cons i j g f p,q⟩

end StockSponsor.Live.Gentzen.Script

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

structure Physical (h : Phase) (y : Move k) (q : Account.Record k) : Prop where
  edit : q.action = .edit h y
  quiet : q.reply = none
  decreases : q.dst.Lower q.src
  bill : Plan.Bill q.src q.dst y
  price : (Account.decode h q.src.code).1 = (Account.decode h q.dst.code).1 + y.cost
  cap : y.cost ≤ 5
  debt : y.cost = 0 → (Account.decode h q.dst.code).2 < (Account.decode h q.src.code).2
  accepted : ∃ C, y.atGoal C ∧ y.src.audit k C = true ∧ y.dst.audit k C = true

theorem detailed {q : Account.Record k} (m : q ∈ (compile i).log o)
    (a : q.action = .edit h y) : Physical h y q := by
  obtain ⟨g,c⟩ := (pays i o).2.2 _ m
  obtain ⟨l,z,b⟩ := List.append_of_mem m
  have p := (pays i o).2.1
  rw [b] at p
  have d : q.dst.Lower q.src := by cases p.split.2 with | cons _ _ e => exact e
  have u := exactEdit (i:=i) (o:=o) (a ▸ List.mem_map_of_mem (f:=Entry.action) m)
  obtain ⟨s,e,t,d'⟩ := q
  cases a
  exact ⟨rfl,c.1,d,c.2,g.1,g.2.1,g.2.2,u⟩

theorem placedAt (a : schedule i o = M ++ b::N) (u : b.moves[n]? = some y) :
    ∃ q, ((compile i).log o)[index i o M.length+n]? = some q ∧ Physical b.phase y q := by
  have p := layout i o
  rw [a] at p
  have c := (bounds p).2.1 u
  rw [actions,List.getElem?_map] at c
  obtain ⟨q,v,w⟩ := Option.map_eq_some_iff.mp c
  exact ⟨q,v,detailed (List.mem_of_getElem? v) w⟩

#print axioms detailed
#print axioms placedAt
end Auto
end StockSponsor.Live.Gentzen.Bare
