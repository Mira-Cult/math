import OperationalController.Physical.PublicationStability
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

namespace Strategy
variable (f : Strategy i)

def replies (f : Strategy i) : List Nat → List Tree
  | [] => []
  | x::w => print i w.length x (press i.goal (f.pick w x).run.finish)::f.replies w

theorem copies (w : List Nat) : Cover.Copies (reserve i) (f.replies w) w := by
  induction w with
  | nil => trivial
  | cons x w ih =>
    exact ⟨audited w.length x ((f.pick w x).run.output (f.pick w x).accepted),ih⟩

theorem exposed (i : Input k) (j x : Nat) (t : CutTree) :
    press (Package.respond (reserve i) j x).goal (place i j x t) =
      print i j x (press i.goal t) := by
  change press (goal i j x) (place i j x t) = _
  rw [place,Path.clean,Printed.press]
  rfl

theorem archive_print (w : List Nat) :
    press (page i w) (f.archive w) =
      Cover.fold (reserve i) (Carry.baseAt (reserve i) w) (f.replies w) := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    have a : RichGentzen.bound (Carry.baseAt (reserve i) w) =
        RichGentzen.bound (Carry.baseAt (reserve i) (x::w)) := Carry.height ..
    change press (endAt _ (w.length+1) (Carry.baseAt (reserve i) (x::w))) _ = _
    rw [archive,wrap,Carry.extend,Carry.print a,exposed]
    have b : Cover.reply (print i w.length x (press i.goal (f.pick w x).run.finish)) = x := by
      unfold Cover.reply
      rw [Package.audited (audited (i:=i) w.length x ((f.pick w x).run.output (f.pick w x).accepted))]
      rfl
    change press (endAt _ w.length (Carry.baseAt (reserve i) w)) _ = _ at ih
    rw [ih,replies,Cover.fold,(f.copies w).card,b,Carry.fold_eq a]

#print axioms archive_print
end Strategy
end StockSponsor.Live.Gentzen.Bare
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen.Cover
open RichGentzen Signed
open Aperture.Bridge (PR)
open WOEditor (negated)
open WOEditor.Dialogue (History)
variable {k n x y : Nat} {i : Input k} {p : PR 2} {H : History}
  {l : List Tree} {w : List Nat} {u : Tree}

def combine (i : Input k) (p : PR 2) (H : History) (n x y : Nat)
    (l : List Tree) (u : Tree) : Tree :=
  let C := boundary i p H
  let a := trial (required i p) n C
  let D := Path.goal a C
  Path.put a (.andF (inner p n) (atom i (n+2))
    (pairProof p n x y (neg (inner p n)::D) u)
    (weaken (neg (atom i (n+2))::C) (neg (atom i (n+2))::D) (fold i C l)))

def publish (i : Input k) (p : PR 2) (l : List Tree) (u : Tree) : Tree :=
  let w := l.map reply
  combine i p (ledger w) (w.length-2) (w[1]?.getD 0) (w.headD 0) l u

end StockSponsor.Live.Gentzen.Cover
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen
open RichGentzen Signed
open RichGentzen.Internal (CutTree)
open StockLogicalBase (embed embed_check)
open Printed (cuts)
variable {k : Nat} {C D : Br} {t u : CutTree}
open Printed (press)
open Cover (Givens atom ruleAt clause)
open WOEditor.Dialogue (History Facts)
namespace Online
variable {i : Input k} {j x : Nat} {a b : E} {H : History} {w : List Nat}
namespace Join
open Aperture.Bridge (PR)
open Cover (pairPath boundary)
open WOEditor (negated)
variable {n y : Nat} {p : PR 2}

theorem equal (i : Input k) (p : PR 2) (H : History) (n x y : Nat) (t u : CutTree)
    (l : List Tree) (h : press (target i (n+2) H) u = Cover.fold i (arena i H) l) :
    press (boundary i p H) (put i p H n x y t u) =
      Cover.combine i p H n x y l (press (ground p x y) t) := by
  have f := Carry.full i H H p
  have d : RichGentzen.bound (target i (n+2) H) =
      RichGentzen.bound (endAt i (n+2) (boundary i p H)) := Carry.stable f _
  rw [put,Path.clean,press,press,h,Carry.fold_eq f,Carry.weaken_eq d rfl]
  erw [print]
  rfl

#print axioms equal
end Join
end Online
end StockSponsor.Live.Gentzen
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

def publication (v : Window d) (r : Receipt v.job.1) :=
  Cover.publish (reserve i) v.job.1.code (f.replies r.tape) r.arithmetic.result

def finalProof (v : Window d) (r : Receipt v.job.1) :=
  Dock.put i v.job.1.code (f.archive r.tape) (embed r.arithmetic.result)

theorem pressed (a : v.Executed o n r) :
    press (Dock.goal i v.job.1.code (f.archive r.tape)) (f.finalProof v r) = f.publication v r := by
  obtain ⟨h,d,b,c,_⟩ := Dock.recoverable a (f.saved r.tape)
  have x := (Assignment.pair a).2.2.1
  have e := f.archive_print r.tape
  rw [page,x] at e
  rw [finalProof,Dock.goal,Dock.put,d,b,c,h,Join.equal _ _ _ _ _ _ _ _ _ e,Printed.same,
    publication,Cover.publish,(f.copies _).replies]
  rw [h] at b c d
  rw [d,b,c]

#print axioms pressed
theorem publication_eq (a : v.Executed o n r) :
    f.actualPublication v r = f.publication v r := f.pressed a
#print axioms publication_eq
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

theorem activeStatement (e : Window.select i = some v) (b : v.Executed o n r) :
    let p := compile i
    let f := Strategy.revised v
    let j := v.slot.doneAt r
    charges (p.log o) = f.fees r.tape + (j.balance + r.arithmetic.balance) ∧
    (p.log o).length = ((v.pilot.history o).length + f.visits r.tape + (n+2)) +
      (j.visits + r.arithmetic.visits + 4 +
        (2 * rules (f.publication v r) + Forge.renamings (f.code v r) + 1)) ∧
    (p.actions o).filterMap Event.motor = (v.pilot.history o).map Entry.action := by
  have h := activeStatementActual e b
  dsimp only at h ⊢
  rw [(Strategy.revised v).publication_eq b] at h
  exact h

#print axioms activeStatement
end Auto
end StockSponsor.Live.Gentzen.Bare
