import OperationalController.Physical.PrintedPlan
/-! Actual revised assignment and issued ordered plans over every reply
prefix, with the same original theorem and exact command stream. -/
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen.Bare.Chain
variable {k : Nat}
def charge (l : List (Move k)) := (l.map Move.cost).sum
end StockSponsor.Live.Gentzen.Bare.Chain
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen.Bare
open RichGentzen Signed
open StockLogicalBase (embed embed_check)
open RichGentzen.Internal (CutTree)
open Printed (press cuts)
variable {k n m j x : Nat} {i : Input k} {t u : CutTree} {C D : Br}
namespace Plan
variable {z : Zipper}

def index (p : Plan k C t n m) (a : C = D) (b : t = u) (c : n = j) (d : m = x) :
    Plan k D u j x := a ▸ b ▸ c ▸ d ▸ p

theorem end_index (p : Plan k C t n m) (a : C = D) (b : t = u) (c : n = j) (d : m = x) :
    (p.index a b c d).finish = p.finish := by cases a; cases b; cases c; cases d; rfl

theorem moves_index (p : Plan k C t n m) (a : C = D) (b : t = u) (c : n = j) (d : m = x) :
    (p.index a b c d).moves = p.moves := by cases a; cases b; cases c; cases d; rfl

def frame (z : Zipper) (h : Zipper.cost z = 0) :
    {t : CutTree} → {n m : Nat} → Plan k (Zipper.goal z C) t n m →
      Plan k C (Zipper.put z t) n m
  | _,_,_, .done t p e => .done _ p (by rw [Zipper.count,h,e])
  | _,_,_, .step a g p e r =>
    (Plan.step (a.under z) (a.within g) p e (fun _ =>
      (frame z h (r ())).index rfl (a.placed z).2.symm rfl rfl)).index rfl (a.placed z).1 rfl rfl

theorem framed (h : Zipper.cost z = 0) (p : Plan k (Zipper.goal z C) t n m) :
    (frame z h p).finish = Zipper.put z p.finish ∧
    (frame z h p).moves = p.moves.map (fun a => a.under z) := by
  induction p with
  | done => exact ⟨rfl,rfl⟩
  | step a g p e r ih =>
    simp only [frame,end_index,moves_index,finish,moves]
    exact ⟨(ih ()).1,congrArg ((a.under z) :: ·) (ih ()).2⟩

#print axioms frame
#print axioms framed
end Plan
end StockSponsor.Live.Gentzen.Bare

set_option autoImplicit false
namespace StockSponsor.Live.Gentzen
open WOEditor.Direct (Source)
open StockIndexedSourceScopedRoute (lookupScope)
open Aperture.Descent (Stream)
open Aperture.Graded (prefixOf)
variable {k : Nat} {i j : Input k}

structure Assignment (i : Input k) where
  current : List Nat → Input k
  scope : ∀ w, (current w).root.context = i.root.context
  statement : ∀ w, (current w).sequent = i.sequent

namespace Assignment

def fixed (i : Input k) : Assignment i :=
  ⟨fun _ => i,fun _ => rfl,fun _ => rfl⟩

def revised (v : Window i) : Assignment i :=
  ⟨v.slot.live,fun _ => rfl,fun _ => rfl⟩


end Assignment
end StockSponsor.Live.Gentzen

set_option autoImplicit false
namespace StockSponsor.Live.Gentzen.Bare
open RichGentzen Signed
open StockLogicalBase (embed embed_check)
open RichGentzen.Internal (CutTree)
open Printed (press cuts)
variable {k n m j x : Nat} {i : Input k} {t u : CutTree} {C D : Br}
variable {w : List Nat}

structure Task (i : Input k) where
  start : CutTree
  accepted : start.audit k i.goal = true
  fee : Nat
  debt : Nat
  run : Plan k i.goal start fee debt

structure Strategy (i : Input k) where
  pick : List Nat → Nat → Task i

namespace Task
variable (a : Task i)

theorem valid : a.run.finish.audit k i.goal = true := a.run.audited a.accepted

theorem cost : a.fee = Chain.charge a.run.moves := a.run.receipt.2.1

theorem required (h : 0 < cuts a.start) :
    ∃ z ∈ a.run.moves, cuts z.dst < cuts z.src := by
  obtain ⟨z,m,q⟩ := a.run.needed h
  exact ⟨z,m,z.strict.mpr q⟩

theorem sameGoal (f : Assignment i) (w : List Nat) : (f.current w).goal = i.goal := by
  unfold Input.goal
  rw [f.scope,f.statement]

def issued (f : Assignment i) (w : List Nat) : Task i :=
  let j := f.current w
  have e := sameGoal f w
  let b := Input.Board.first j
  ⟨b.view,e ▸ b.audited,b.wages,b.debt,(Plan.live b).index e rfl rfl rfl⟩

theorem original (f : Assignment i) (w : List Nat) :
    let j := f.current w
    let a := issued f w
    a.start = (Eager.input j.high j.handle).erase ∧
    a.run.finish = embed j.result ∧
    a.run.moves.map Move.command ++ [.publish j j.result] = j.actions := by
  dsimp only [issued]
  erw [Plan.end_index,Plan.moves_index]
  exact ⟨Input.Board.outset _,Plan.launched _⟩

end Task

namespace Strategy

def live (f : Assignment i) : Strategy i := ⟨fun w x => Task.issued f (x::w)⟩
def fixed (i : Input k) := live (Assignment.fixed i)
def revised (v : Window i) := live (Assignment.revised v)

def Active (s : Strategy i) := ∀ w x, 0 < cuts (s.pick w x).start


#print axioms Task.original
#print axioms revised
end Strategy
end StockSponsor.Live.Gentzen.Bare
