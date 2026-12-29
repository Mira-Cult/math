import OperationalController.Physical.DockJoin
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen
open WOEditor.Direct (Source)
open WOEditor.Direct.Terminal (asks)
open WOEditor.Direct.Terminal renaming advance → physical
open Aperture.Descent (Stream)
variable {k n : Nat} {i : Input k} {s : Source k} {o : Stream}

def Receipt.arithmetic (r : Receipt s) : Input k := Input.closedInput s.level _ r.ground r.checked

namespace Window

def invoice (v : Window i) (j : Input k) : Option (Input k) :=
  if v.present j then (v.slot.ticket j).map Receipt.arithmetic else none

end Window
end StockSponsor.Live.Gentzen
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen.Assignment
open Aperture.Descent (Stream)
open Aperture.Graded (prefixOf)
variable {k n : Nat} {j : Input k} {v : Window j} {r : Receipt v.job.1} {o : Stream}
theorem pair (a : v.Executed o n r) :
    r.tape = r.y :: r.x :: (prefixOf n o).reverse ∧ r.index = n ∧
    r.tape.length = n+2 ∧ Gentzen.ledger r.tape = sample o (n+2) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,b,_⟩ := a
  exact ⟨by rw [b.a,b.b,Trial.history b],b.index,by
    rw [Trial.history b,List.length_cons,List.length_cons,List.length_reverse,card],b.seenAll⟩

end StockSponsor.Live.Gentzen.Assignment

section

/-!
**Search terms** · splice the arithmetic reduction onto the exact
accumulated proof | compute both witnesses and the diagram from its
literal clash support | retain it at a fixed sibling address.
-/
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
open Aperture.Bridge (PR)
namespace Dock
variable {p : PR 2}

def goal (i : Input k) (p : PR 2) (u : CutTree) :=
  Cover.boundary (reserve i) p (ledger (recover u))

def put (i : Input k) (p : PR 2) (u t : CutTree) :=
  let w := recover u
  Join.put (reserve i) p (ledger w) (w.length-2) (w[1]?.getD 0) (w.headD 0) t u

def right (i : Input k) (p : PR 2) (u t : CutTree) :=
  let w := recover u
  Join.progress (reserve i) p (ledger w) (w.length-2) (w[1]?.getD 0) (w.headD 0) t

def left (i : Input k) (p : PR 2) (u : CutTree) :=
  let w := recover u
  Join.arithmetic (reserve i) p (ledger w) (w.length-2) (w[1]?.getD 0) (w.headD 0) u

theorem splice (i : Input k) (p : PR 2) (u t : CutTree) :
    Zipper.put (left i p u) t = put i p u t ∧ Zipper.put (right i p u t) u = put i p u t :=
  Join.restore ..

theorem seats (i : Input k) (p : PR 2) (u t : CutTree) :
    Zipper.atPath (put i p u t) (Zipper.path (left i p u)) = some (left i p u,t) ∧
    Zipper.atPath (put i p u t) (Zipper.path (right i p u t)) = some (right i p u t,u) :=
  Join.located ..

theorem count (i : Input k) (p : PR 2) (u t : CutTree) :
    cuts (put i p u t) = cuts t + cuts u := Join.total ..

theorem recoverable (a : v.Executed o n r) (h : Saved i r.tape u) :
    recover u = r.tape ∧ (recover u).length - 2 = n ∧
    (recover u)[1]?.getD 0 = r.x ∧ (recover u).headD 0 = r.y ∧
    goal i v.job.1.code u = Cover.boundary (reserve i) v.job.1.code (sample o (n+2)) := by
  obtain ⟨g,_,x,l⟩ := Assignment.pair a
  rw [goal,show recover u = r.tape from recovered h.1,x,l]
  refine ⟨rfl,rfl,?_,?_,rfl⟩ <;> rw [g] <;> rfl

theorem selected (a : v.Executed o n r) (h : Saved i r.tape u) (C : Br) :
    Zipper.goal (left i v.job.1.code u) C = r.arithmetic.goal := by
  obtain ⟨_,_,b,c,_⟩ := recoverable a h
  rw [left,b,c,show r.arithmetic.goal = Join.ground v.job.1.code r.x r.y from
    Input.closed_goal v.job.1.level _ _ r.checked]
  unfold Join.arithmetic Zipper.goal
  rw [List.foldl_append,List.foldl_cons,List.foldl_append]
  rfl

theorem checked (a : v.Executed o n r) (h : Saved i r.tape u)
    (e : t.audit k r.arithmetic.goal = true) :
    (put i v.job.1.code u t).audit k (goal i v.job.1.code u) = true := by
  obtain ⟨g,_,x,_⟩ := Assignment.pair a
  obtain ⟨d,n',b,c,_⟩ := recoverable a h
  have m := h.1
  rw [page,x] at m
  rw [show r.arithmetic.goal = Join.ground v.job.1.code r.x r.y from
    Input.closed_goal v.job.1.level _ _ r.checked] at e
  rw [put,goal,n',b,c,d]
  apply Join.checked _ _ ((Bool.and_eq_true _ _ |>.mp e).2)
    ((Bool.and_eq_true _ _ |>.mp m).2)
  · rw [g,ledger,ledger,List.length_reverse,card]
    exact List.mem_cons_of_mem _ List.mem_cons_self
  · rw [g,ledger,List.length_cons,List.length_reverse,card]; exact List.mem_cons_self

#print axioms splice
#print axioms seats
#print axioms count
#print axioms recoverable
#print axioms selected
#print axioms checked
end Dock
end StockSponsor.Live.Gentzen.Bare

end

section

/-!
**Search terms** · exact proof and original marked input at handover |
literal equality with the ordinary signed publication after pressing
the final contextual reduction.
-/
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

theorem content (a : v.Executed o n r) : tape (v.pilot.history o) = r.tape := by
  have old (w : List Nat) : (ledger w).map Prod.snd = w := by
    induction w with
    | nil => rfl
    | cons x w ih => exact congrArg (List.cons x) ih
  rw [tape,(v.pilotComparison o).2.1,a.queries,←a.answers.2.1,old]

theorem returned (a : v.Executed o n r) :
    (f.driver v).result o = (v.slot.doneAt r,f.archive r.tape) ∧
    v.invoice (v.slot.doneAt r) = some r.arithmetic ∧
    ((f.driver v).history o).map Entry.action = f.expand (v.pilot.history o) [] ∧
    (Gentzen.replies ((f.driver v).history o)).reverse = sample o (n+2) := by
  obtain ⟨e,b,d,_⟩ := f.replay v.pilotRoom [] o
  rw [content a,List.append_nil,a.pilotCore.1] at d
  exact ⟨d,(by obtain ⟨_,_,_,_,_,_,_,_,_,_,_,d,_,_⟩ := a; simp only [Window.invoice,Window.rightSeen,↓reduceIte,v.slot.load d,Option.map_some]),e,
    (congrArg List.reverse (b.trans (v.pilotComparison o).2.1)).trans a.queries⟩

#print axioms returned
end Strategy
end StockSponsor.Live.Gentzen.Bare
end
section

/-!
**Search terms** · paid terminal suffix | ordinary main board at
width one, arithmetic board as a literal subproof at width zero,
same normal form passed to the signed assembler. All continuations
consume the actual delivery of the preceding reduction.
-/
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
open Aperture.Bridge (PR)
namespace Dock
variable (i : Input k) (p : PR 2)

def assemble (u : CutTree) (main : Tree) (t : CutTree) :=
  (Forge.execute k main (Forge.sheet (goal i p u) (put i p u t))).relabel Event.write

def arithmetic (u : CutTree) (main : Tree) (j : Input k) :
    Program k Output (Mark.top _ 0) :=
  let b := Input.Board.first j
  .tick (.join j u (put i p u b.view)) (Mark.under _ 0 b.wages (b.debt+1)) (fun _ =>
    (Plan.start j).play (Finish.reserve _) .arithmetic (left i p u) (put i p u)
      (fun t _ => assemble i p u main t))

def solve (u : CutTree) (main : Tree) : Option (Input k) → Program k Output (Mark.top _ 0)
  | some j => arithmetic i p u main j
  | none => .stop (main,none)

def suffix (u : CutTree) (j : Input k) (b : Option (Input k)) :
    Program k Output (Mark.top _ 1) :=
  let x := Input.Board.first j
  .tick (.begin j u x.view) (Mark.under _ 1 x.wages x.debt) (fun _ =>
    (Plan.start j).play (service _) .main [] id
      (fun t _ => solve i p u (press j.goal t) b))

def arithLog (u : CutTree) (j : Input k) :=
  Event.join j u (put i p u (Input.Board.first j).view) ::
    (((Plan.start j).moves.map (fun z => Event.edit .arithmetic (z.under (left i p u)))) ++
      [.close .arithmetic (put i p u (embed j.result))])

theorem suffixLog (u : CutTree) (j : Input k) (b : Option (Input k)) :
    Script.Front (suffix i p u j b) (mainLog u j) (solve i p u j.result b) := by
  have a := (Plan.start j).played (service _) .main [] id
    (fun t (_ : Unit) => solve i p u (press j.goal t) b)
  rw [(Plan.launched j).1,Printed.same] at a
  exact .cons a

theorem secondLog (u : CutTree) (main : Tree) (j : Input k) :
    Script.Front (arithmetic i p u main j) (arithLog i p u j)
      (assemble i p u main (embed j.result)) := by
  have a := (Plan.start j).played (Finish.reserve _) .arithmetic (left i p u) (put i p u)
    (fun t (_ : Unit) => assemble i p u main t)
  rw [(Plan.launched j).1] at a
  exact .cons a

theorem quiet (u : CutTree) (j : Input k) (b : Option (Input k)) :
    (suffix i p u j b).reads = .leaf := by
  rw [(suffixLog ..).reads]
  cases b with
  | none => rfl
  | some b =>
    rw [solve,(secondLog ..).reads,assemble]
    exact ((Forge.issued ..).relabeled Event.write).reads

#print axioms suffix
#print axioms suffixLog
#print axioms secondLog
#print axioms quiet
end Dock
end StockSponsor.Live.Gentzen.Bare

end

section

/-!
**Search terms** · prices of both terminal reductions | their
launch uses exactly the source balance, each closed board has
zero balance, the assembly trace uses its own instruction marks.
-/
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
open Aperture.Bridge (PR)
namespace Dock
variable (i : Input k) (p : PR 2)

theorem invoice (h : cuts u = 0) (j : Input k) (b : Option (Input k)) :
    (suffix i p u j b).Every Event.Billed := by
  rw [suffix]
  refine ⟨trivial,Plan.priced _ _ _ _ _ _ (fun _ a => a) ?_⟩
  intro y _
  cases b with
  | none => trivial
  | some d =>
    rw [solve,arithmetic]
    refine ⟨trivial,Plan.priced _ _ _ _ _ _ ?_ (fun _ _ => written _)⟩
    intro z q
    rw [count,q,h]

end Dock

namespace Strategy
variable (f : Strategy i)

def assemble (v : Window d) (pair : Input k × CutTree) :=
  Dock.suffix i v.job.1.code pair.2 pair.1 (v.invoice pair.1)

def machine (v : Window d) :=
  (f.driver v).attach id (assemble (i:=i) v) (f.ends v)

theorem sameReader (v : Window d) :
    (f.machine v).reads = Aperture.Tier.Source.Target.tree v.job.1.reader false := by
  rw [machine,Script.reads,Script.attachedTree id (assemble (i:=i) v) (f.ends v) (fun _ => false)
    (fun _ => Dock.quiet ..)]
  exact (f.relayReads v.pilotRoom []).trans (v.pilotReads)

theorem paid (v : Window d) (o : Stream) :
    Script.Paid o (Motor.start v.job.1).mark ((f.machine v).history o) ((f.machine v).terminal o) :=
  Script.paid ..

theorem assembled (a : v.Executed o n r) :
    let suffix := Dock.suffix i v.job.1.code (f.archive r.tape) (v.slot.doneAt r)
      (some r.arithmetic)
    (f.machine v).history o = (f.driver v).history o ++ suffix.history o ∧
    (f.machine v).result o = suffix.result o ∧
    (f.machine v).terminal o = suffix.terminal o := by
  obtain ⟨h,m,_⟩ := f.returned a
  have e := Script.attached id (assemble (i:=i) v) (f.ends v) o
  rw [h,assemble] at e
  dsimp only at e
  rw [m] at e
  have y : Entry.rename (id : Event k → Event k) (g:=k-2) = id := rfl
  rw [y,List.map_id] at e
  exact e

#print axioms Dock.invoice
#print axioms sameReader
#print axioms paid
#print axioms assembled
end Strategy
end StockSponsor.Live.Gentzen.Bare

end

