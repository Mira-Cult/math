import OperationalController.Physical.PrintedZipper
/-! Actual original ordered contextual move, executable paid plan and
complete original normalizer schedule. -/


/-!
**Search terms** · contextual guarded Gentzen move | reduction at
an arbitrary subproof | select the original Live command inside an
unchanged arbitrary cut context, including its untouched siblings.
-/
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen.Bare
open RichGentzen Signed
open StockLogicalBase (embed embed_check)
open RichGentzen.Internal (CutTree)
open Printed (press cuts)
variable {k n m j x : Nat} {i : Input k} {t u : CutTree} {C D : Br}

structure Move (k : Nat) where
  job : Input k
  board : job.Board
  op : job.Command
  next : board.sheet.first = some op
  port : Zipper

namespace Move
variable (a : Move k)

def direct (b : i.Board) (z : i.Command) (h : b.sheet.first = some z) : Move k :=
  ⟨i,b,z,h,[]⟩

def src := Zipper.put a.port a.board.view
def dst := Zipper.put a.port (a.board.turn a.op a.next).view
def cost := costSteps a.job.high a.op.2.2
def atGoal (C : Br) := Zipper.goal a.port C = a.job.goal

def under (z : Zipper) : Move k := {a with port := z ++ a.port}

theorem placed (z : Zipper) :
    (a.under z).src = Zipper.put z a.src ∧ (a.under z).dst = Zipper.put z a.dst :=
  ⟨Zipper.append ..,Zipper.append ..⟩

theorem within {z : Zipper} (h : a.atGoal (Zipper.goal z C)) : (a.under z).atGoal C := by
  unfold atGoal under Zipper.goal at *
  rw [List.foldl_append]
  exact h

/-- Initial audit supplies the legality of all the surrounding rules.
The selected board supplies the new proof of the *same* premise. -/
theorem preserves (g : a.atGoal C) (h : a.src.audit k C = true) :
    a.dst.audit k C = true := by
  apply (Zipper.replace h (Zipper.get a.port a.board.view) _).1
  rw [show Zipper.goal a.port C = a.job.goal from g]
  exact (Bool.and_eq_true _ _ |>.mp (a.board.turn a.op a.next).audited).2

theorem strict : cuts a.dst < cuts a.src ↔ Printed.Drop a.job a.op :=
  (Zipper.decrease _).trans (Input.drops a.board a.next)

theorem selected :
    ∃ v w, Display.Exact a.job.high a.board.sheet v a.op
      (a.board.turn a.op a.next).sheet w ∧
      Zipper.atPath a.src (Zipper.path a.port) = some (a.port,v.erase) ∧
      Zipper.atPath a.dst (Zipper.path a.port) = some (a.port,w.erase) ∧
      a.src = Zipper.put a.port v.erase ∧ a.dst = Zipper.put a.port w.erase ∧
      (a.src = a.dst ↔ v.erase = w.erase) ∧
      (cuts a.dst < cuts a.src ↔ cuts w.erase < cuts v.erase) := by
  obtain ⟨v,w,e⟩ := Printed.situated a.board a.next
  obtain ⟨s,d⟩ := Prod.mk.inj (Option.some.inj
    ((Input.recorded a.board a.next).symm.trans (Input.exactEdit (x:=a.board) e)))
  refine ⟨v,w,e,?_⟩
  rw [src,dst,s,d]
  exact ⟨Zipper.get ..,Zipper.get ..,rfl,rfl,Zipper.faithful _,Zipper.decrease _⟩

#print axioms within
#print axioms preserves
#print axioms strict
#print axioms selected
end Move
end StockSponsor.Live.Gentzen.Bare



/-!
**Search terms** · paid contextual reduction schedule | finite or
suspended local moves, no prescribed order | exact cost of every
selected Live command and secondary debt on zero prices. A delivery
requires *all* remaining cut occurrences to have disappeared.
-/
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen.Bare
open RichGentzen Signed
open StockLogicalBase (embed embed_check)
open RichGentzen.Internal (CutTree)
open Printed (press cuts)
variable {k n m j x : Nat} {i : Input k} {t u : CutTree} {C D : Br}

inductive Plan (k : Nat) (C : Br) : CutTree → Nat → Nat → Type where
  | done (t : CutTree) {l d : Nat} (closed : l = 0) (clear : cuts t = 0) : Plan k C t l d
  | step (a : Move k) (g : a.atGoal C) {l d r e : Nat}
      (pay : l = r + a.cost) (less : a.cost = 0 → e < d)
      (resume : Unit → Plan k C a.dst r e) : Plan k C a.src l d

inductive Chain (k : Nat) (C : Br) : CutTree → List (Move k) → CutTree → Prop where
  | nil (t : CutTree) : Chain k C t [] t
  | cons {t : CutTree} {l : List (Move k)} (a : Move k)
      (g : a.atGoal C) (tail : Chain k C a.dst l t) : Chain k C a.src (a::l) t

namespace Chain
variable {l : List (Move k)}

theorem audit (e : Chain k C t l u) (h : t.audit k C = true) : u.audit k C = true := by
  induction e with
  | nil => exact h
  | cons a g _ ih => exact ih (a.preserves g h)

/-- Every positive start forces at least one genuine local loss. This
does not assume monotonicity of the intermediate cut count. -/
theorem required (e : Chain k C t l u) (h : cuts u < cuts t) :
    ∃ a ∈ l, Printed.Drop a.job a.op := by
  induction e with
  | nil => exact False.elim (Nat.lt_irrefl _ h)
  | cons a _ _ ih =>
    by_cases b : cuts a.dst < cuts a.src
    · exact ⟨a,List.mem_cons_self,a.strict.mp b⟩
    obtain ⟨z,w,r⟩ := ih (Nat.lt_of_lt_of_le h (Nat.le_of_not_lt b))
    exact ⟨z,List.mem_cons_of_mem _ w,r⟩

end Chain

namespace Plan

def finish : {t : CutTree} → {n m : Nat} → Plan k C t n m → CutTree
  | _,_,_, .done t _ _ => t
  | _,_,_, .step _ _ _ _ r => (r ()).finish

def moves : {t : CutTree} → {n m : Nat} → Plan k C t n m → List (Move k)
  | _,_,_, .done .. => []
  | _,_,_, .step a _ _ _ r => a :: (r ()).moves

variable (p : Plan k C t n m)

theorem receipt : Chain k C t p.moves p.finish ∧
    n = (p.moves.map Move.cost).sum ∧ cuts p.finish = 0 := by
  induction p with
  | done t z e => exact ⟨.nil _,z,e⟩
  | step a g pay _ r ih =>
    obtain ⟨b,h,q⟩ := ih ()
    exact ⟨.cons a g b,pay.trans ((Nat.add_comm ..).trans (congrArg (a.cost + ·) h)),q⟩

theorem clean : cuts p.finish = 0 := p.receipt.2.2

theorem needed (h : 0 < cuts t) : ∃ a ∈ p.moves, Printed.Drop a.job a.op :=
  p.receipt.1.required (p.clean.symm ▸ h : cuts p.finish < cuts t)

theorem audited (h : t.audit k C = true) : p.finish.audit k C = true :=
  p.receipt.1.audit h

theorem output (h : t.audit k C = true) : (press C p.finish).audit k C = true :=
  Printed.normal (p.audited h) p.clean

#print axioms Chain.required
#print axioms receipt
#print axioms needed
#print axioms output
end Plan
end StockSponsor.Live.Gentzen.Bare



/-!
**Search terms** · original unwrapped proof | live evaluation of
ordinary cuts, exact source wallet and zero-charge debt | identical
selected addresses, command order and printed normal form.
-/
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen.Bare
open RichGentzen Signed
open StockLogicalBase (embed embed_check)
open RichGentzen.Internal (CutTree)
open Printed (press cuts)
variable {k n m j x : Nat} {i : Input k} {t u : CutTree} {C D : Br}

def Move.command (a : Move k) : Op k := .edit a.job a.op

namespace Plan

def live (b : i.Board) : Plan k i.goal b.view b.wages b.debt :=
  match h : b.sheet.first with
  | none => .done b.view (b.paidOut h) (by rw [b.printed h,Printed.clear])
  | some z =>
    .step (Move.direct b z h) rfl (b.exact h).1 (b.exact h).2 (fun _ => live (b.turn z h))
termination_by b
decreasing_by exact decreases i.high h

theorem same {p q : i.Sheet} {es : List i.Command}
    (a : Trace i.high p es q) (reach : ∃ xs, Trace i.high (start i.handle) xs p)
    (closed : q.todo = []) :
    let b : i.Board := ⟨p,reach⟩
    (live b).finish = embed i.result ∧
    (live b).moves.map Move.command = es.map (fun z => (.edit i z : Op k)) := by
  dsimp only
  induction a with
  | nil p =>
    let b : i.Board := ⟨p,reach⟩
    have e := p.closed.mpr closed
    rw [live]
    split
    · exact ⟨(b.printed e).trans (congrArg embed (b.print e).property),rfl⟩
    · rename_i z h; cases e.symm.trans h
  | @cons p q j x es e a ih =>
    rw [live]
    split
    · rename_i h; cases e.symm.trans h
    · rename_i z h
      cases Option.some.inj (e.symm.trans h)
      obtain ⟨d,v⟩ := ih (Input.Board.turn (i:=i) ⟨p,reach⟩ _ e).reached closed
      exact ⟨d,congrArg (List.cons (.edit i (j,x) : Op k)) v⟩

def start (i : Input k) := live (Input.Board.first i)

theorem launched (i : Input k) :
    (start i).finish = embed i.result ∧
    (start i).moves.map Move.command ++ [.publish i i.result] = i.actions := by
  obtain ⟨a,b⟩ := same (i:=i) (run i.high i.handle).actual
    (Input.Board.first i).reached (run i.high i.handle).closed
  exact ⟨a,congrArg (fun l : List (Op k) => l ++ [.publish i i.result]) b⟩

#print axioms live
#print axioms same
#print axioms launched
end Plan
end StockSponsor.Live.Gentzen.Bare
