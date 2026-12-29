import OperationalController.Physical.ResidualCore
/-! The literal original Window.execute theorem, without importing
unrelated optimization/readback lanes. -/
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen
open WOEditor.Direct (Source)
open WOEditor.Direct.Terminal (asks)
open RichGentzen (Tree)
variable {k : Nat} {s : Source k}

set_option genSizeOf false in
inductive Observation (I : Type) (Z : I → Type) (S : Type) (U M : S → Type) where
  | edit (i : I) (z : Z i)
  | publish (i : I) (t : Tree)
  | advance {s : S} (u : U s) (x y : M s)
  | install {s : S} (u : U s) (x : M s)

abbrev Op (k : Nat) := Observation (Input k) Input.Command (Source k) Use Motor

abbrev Output := Tree × Option Tree
abbrev Program (k : Nat) (m : Mark (k-2)) := Script (k-2) (Op k) Output m

namespace Input

def amount (i : Input k) (d : Nat) := (Board.first i).rank d

def execute (i : Input k) {d : Nat}
    (f : {t : Tree // t = i.result} → Route (k-2) (Op k) Output d) :
    Program k (i.amount d) :=
  Board.play (fun z => .edit i z) (.publish i) f (Board.first i)

def actions (i : Input k) : List (Op k) :=
  (run i.high i.handle).log.map (fun z => (.edit i z : Op k)) ++ [.publish i i.result]

theorem faithful (i : Input k) {d : Nat}
    (f : {t : Tree // t = i.result} → Route (k-2) (Op k) Output d) :
    Script.Front (i.execute f) i.actions ((i.resume f).code ()) :=
  front (i:=i) (E:=Op k) (A:=Output) (d:=d) (fun z => .edit i z) (.publish i) f

end Input

namespace Controller

def halt {d : Nat} (h : 0 < d) (a : Output) : Route (k-2) (Op k) Output d :=
  ⟨Mark.coins _ 0 0 0,h,fun _ => .stop a⟩

def emit (t : Tree) (i : Input k) (a : {t : Tree // t = i.result}) :
    Route (k-2) (Op k) Output 1 := halt (by decide) (t,some a.val)

def finish (t : Tree) (i : Input k) : Route (k-2) (Op k) Output 2 :=
  ⟨i.amount 1,show 1 < 2 by decide,fun _ => i.execute (emit t i)⟩

def stopAt (u : Use s) (t : Tree) (x : Motor s) : Route (k-2) (Op k) Output 2 :=
  match Receipt.take s x.val with
  | some r => finish t (r.input u)
  | none => halt (by decide) (t,none)

def demand (u : Use s) (t : Tree) : Program k (Motor.start s).mark :=
  Motor.drive (.advance u) (.install u) (stopAt u t) (Motor.start s)

def room : Option (Job k) → Nat
  | none => 1
  | some j => (Motor.start j.1).mark.width + 1

def route (j : Option (Job k)) (t : Tree) : Route (k-2) (Op k) Output (room j) :=
  match j with
  | none => halt (Nat.zero_lt_succ 0) (t,none)
  | some ⟨s,u⟩ => ⟨(Motor.start s).mark,Nat.lt_succ_self _,fun _ => demand u t⟩

def program (i : Input k) : Program k (i.amount (room (Job.decode k i.root))) :=
  i.execute (fun a => route (Job.decode k i.root) a.val)

theorem first (i : Input k) :
    Script.Front (program i) i.actions ((route (Job.decode k i.root) i.result).code ()) :=
  i.faithful (fun a => route (Job.decode k i.root) a.val)

theorem last (t : Tree) (i : Input k) :
    Script.Front ((finish t i).code ()) i.actions
      (.stop (m := Mark.coins (k-2) 0 0 0) (t,some i.result)) :=
  i.faithful (emit t i)

#print axioms program
#print axioms first
#print axioms last
end Controller
end StockSponsor.Live.Gentzen

namespace StockSponsor.Live.Gentzen
open WOEditor.Direct (Source)
variable {k : Nat} {s : Source k}
namespace Controller
def move (u : Use s) (x y : Motor s) : Op k := .advance u x y
def send (u : Use s) (x : Motor s) : Op k := .install u x
abbrev Log (k : Nat) := List (Entry (k-2) (Op k))


end Controller
namespace Input
variable {b : Mark (k-2)}
def fee (i : Input k) (s : Range (k-2) b) := (Board.first i).price s


end Input
end StockSponsor.Live.Gentzen
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen
open RichGentzen (Tree)
variable {g k : Nat} {E A : Type} {a b c : Mark g}

namespace Script.Front

theorem join {p : Script g E A a} {q : Script g E A b} {u : Script g E A c}
    {l w} (h : Front p l q) (e : Front q w u) : Front p (l++w) u := by
  induction h with
  | nil => exact e
  | cons _ ih => exact .cons (ih e)

end Script.Front

namespace Finish

def floor (g : Nat) := Mark.coins g 0 0 0

def reserve (g : Nat) : Range g (floor g) where
  scale := ⟨fun m n => Mark.coins g 0 m (n+1),by
    intro a b c d
    rw [Mark.smaller]
    omega⟩
  above m n := by
    rw [floor,Mark.smaller]
    omega

def give (t : Tree) (j : Input k) (u : {u : Tree // u = j.result}) :
    Unit → Program k (floor (k-2)) := fun _ => .stop (t,some u.val)

def last (t : Tree) : Option (Input k) → Route (k-2) (Op k) Output 1
  | none => Controller.halt (by decide) (t,none)
  | some j => ⟨j.fee (reserve _),show 0 < 1 by decide,fun _ =>
      Input.Board.serve (reserve _) (fun z => .edit j z) (.publish j) (give t j) (Input.Board.first j)⟩

def run (i : Input k) (b : Option (Input k)) : Route (k-2) (Op k) Output 2 :=
  ⟨i.amount 1,show 1 < 2 by decide,fun _ => i.execute fun t => last t.val b⟩

def output (i : Input k) (b : Option (Input k)) : Output := (i.result,b.map Input.result)
def actions (i : Input k) (b : Option (Input k)) := i.actions ++ (b.toList.flatMap Input.actions)

theorem tail (t : Tree) (b : Option (Input k)) :
    Script.Front ((last t b).code ()) (b.toList.flatMap Input.actions)
      (.stop (m:=floor (k-2)) (t,b.map Input.result)) := by
  cases b with
  | none => exact .nil _
  | some j =>
    simp only [Option.toList_some,List.flatMap_singleton]
    exact Input.Board.cycle (i:=j) (E:=Op k) (reserve _) (fun z => .edit j z)
      (.publish j) (give t j)

theorem trace (i : Input k) (b : Option (Input k)) :
    Script.Front ((run i b).code ()) (actions i b)
      (.stop (m:=floor (k-2)) (output i b)) :=
  (i.faithful (fun t => last t.val b)).join (tail i.result b)


#print axioms run
#print axioms trace
end Finish
end StockSponsor.Live.Gentzen

namespace StockSponsor.Live.Gentzen.Window
open WOEditor.Direct (Source)
variable {k : Nat} {i : Input k}
def completed (v : Window i) (x : Motor v.job.1) : Input k :=
  match Receipt.take v.job.1 x.val with
  | none => i
  | some r => v.slot.doneAt r

def returns (v : Window i) (x : Motor v.job.1) :=
  let j := v.completed x
  Finish.run j (v.recover j)

def main (v : Window i) : Program k (Motor.start v.job.1).mark :=
  Motor.drive (Controller.move v.job.2) (Controller.send v.job.2) v.returns (Motor.start _)


end StockSponsor.Live.Gentzen.Window
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen
open RichGentzen
open WOEditor.Direct (Source)
open WOEditor.Direct.Terminal (asks)
open WOEditor.Direct.Terminal renaming advance → physical
open Aperture.Descent (Stream)

variable {k : Nat} {s : Source k} {x y : Motor s} {o : Stream}
namespace Motor

def saved (x : Motor s) : List Nat := match x.val with
  | .reader z | .work z _ => z.saved

theorem log (e : physical s o x.val = some y.val) :
    y.saved = match asks x.val with
      | none => x.saved
      | some j => o j::x.saved := by
  unfold saved
  generalize x.val = u at e ⊢
  generalize y.val = v at e ⊢
  cases u with
  | reader z =>
    rw [physical] at e
    cases h : WOEditor.Machine.answer z.core with
    | some a =>
      obtain ⟨n,i,j⟩ := a
      rw [h] at e
      cases e
      simp only [asks,(WOEditor.Direct.Terminal.stop h (WOEditor.Machine.body s.reader) o).2]
    | none =>
      rw [h] at e
      cases h' : WOEditor.Machine.site z.core <;>
        simp only [WOEditor.Machine.request,h',WOEditor.Machine.reply,Option.map_eq_some_iff] at e <;>
        obtain ⟨_,⟨_,_,rfl⟩,rfl⟩ := e <;> simp only [asks,h']
  | work z j =>
    rw [physical,Option.map_eq_some_iff] at e
    obtain ⟨_,_,rfl⟩ := e
    rfl


end Motor
end StockSponsor.Live.Gentzen

set_option autoImplicit false
namespace StockSponsor.Live.Gentzen
open WOEditor
open WOEditor.Direct (Source)
open WOEditor.Direct.Terminal (asks)
open WOEditor.Direct.Terminal renaming advance → physical
open Aperture.Descent (Stream)
open Aperture.Graded (prefixOf)

variable {k g n : Nat} {s : Source k} {x y : Motor s} {o : Stream}
  {E A : Type} {a b : Mark g}

def replies (L : List (Entry g E)) := L.filterMap Entry.reply

theorem Script.Front.replies_eq {p : Script g E A a} {q : Script g E A b} {l : List E}
    (h : Front p l q) (o : Stream) : replies (p.history o) = replies (q.history o) := by
  induction h with
  | nil => rfl
  | cons _ ih => exact ih

namespace Motor
theorem fresh {j : Nat} (h : Direct.Terminal.Valid s o x.val) (e : asks x.val = some j) :
    j = x.saved.length := by
  rw [saved]
  generalize x.val = u at h e ⊢
  cases h with
  | work => contradiction
  | @reader m z r =>
    have a := (Machine.availableAt (i := s.reader) r).2.1
    have b := congrArg List.length a
    rw [List.length_reverse,Machine.record,card] at b
    change Machine.site z.core = some j at e
    rw [Machine.site] at e
    split at e
    · exact (Option.some.inj e).symm.trans b.symm
    · contradiction

theorem recorded {change : Motor s → Motor s → E} {L : List (Entry (k-2) E)}
    (h : Direct.Terminal.Valid s o x.val) (v : Replay change o x L y) :
    ledger y.saved = (replies L).reverse ++ ledger x.saved := by
  induction v with
  | nil => rfl
  | @cons x y z l e _ ih =>
    rw [ih (h.spends e).1,log (x:=x) (y:=y) e]
    cases a : asks x.val with
    | none => simp only [replies,List.filterMap_cons,Motor.record,a,Option.map_none]
    | some j =>
      simp only [replies,List.filterMap_cons,Motor.record,a,Option.map_some,
        List.reverse_cons,List.append_assoc,List.singleton_append,ledger]
      rw [fresh h a]

end Motor


end StockSponsor.Live.Gentzen

set_option autoImplicit false
namespace StockSponsor.Live.Gentzen
open Aperture.Descent (Stream)
open WOEditor.Rounds (Same)
variable {k g : Nat} {E A : Type} {m : Mark g}

def consecutive (d : Nat) : WOEditor.Dialogue.History → Prop
  | [] => True
  | (i,_)::l => i = d ∧ consecutive (d+1) l

theorem snoc {d n v : Nat} {l : WOEditor.Dialogue.History}
    (a : consecutive d l) (b : n = d + l.length) :
    consecutive d (l ++ [(n,v)]) := by
  induction l generalizing d with
  | nil => exact ⟨b,trivial⟩
  | cons x l ih =>
    obtain ⟨e,t⟩ := a
    exact ⟨e,ih t (by rw [List.length_cons] at b; omega)⟩

theorem ledger_size (w : List Nat) : (ledger w).length = w.length := by
  induction w <;> simp_all [ledger]

theorem ordered (w : List Nat) : consecutive 0 (ledger w).reverse := by
  induction w with
  | nil => trivial
  | cons _ w ih =>
    rw [ledger,List.reverse_cons]
    exact snoc ih (by rw [List.length_reverse,ledger_size,Nat.zero_add])


end StockSponsor.Live.Gentzen

set_option autoImplicit false
namespace StockSponsor.Live.Gentzen.Window
open WOEditor.Direct.Terminal (Result installed asks)
open WOEditor.Direct.Terminal renaming advance → physical
open Aperture.Descent (Stream)
open Aperture.Bridge (test)
open StockSponsor.Live.Gentzen.Controller (Log)
variable {k n : Nat} {i : Input k} {o : Stream} {v : Window i}

def last (v : Window i) (r : Receipt v.job.1) :=
  Finish.run (v.slot.doneAt r) (some (v.residual r))

def Executed (v : Window i) (o : Stream) (n : Nat) (r : Receipt v.job.1) :=
  ∃ m z q l, ∃ (x : Motor v.job.1) (L : Log k),
    Result v.job.1 o m z n q l ∧
    x.val = .work z (.done (some (q,installed v.job.1 z.saved.reverse q))) ∧
    Motor.Replay (Controller.move v.job.2) o (Motor.start v.job.1) L x ∧ L.length = l ∧
    Receipt.take v.job.1 x.val = some r ∧ r.From o z.saved n q ∧
    v.main.result o = ((v.slot.doneAt r).result,some (v.residual r).result) ∧
    v.main.history o = L ++ ⟨x.mark,Controller.send v.job.2 x,none,(v.last r).root⟩ ::
      ((v.last r).code ()).history o

theorem execute (v : Window i) (o : Stream) : ∃ n r, v.Executed o n r := by
  obtain ⟨m,z,n,q,l,b⟩ := WOEditor.Direct.Terminal.total v.job.1 o
  obtain ⟨x,L,f,a,c⟩ := Motor.segment (Controller.move v.job.2) b.finalState
  obtain ⟨r,h,d⟩ := Receipt.recover b
  rw [← f] at h
  have t : v.returns x = v.last r := by rw [returns,completed,h,v.printed d]; rfl
  have p : asks x.val = none := by rw [f]; rfl
  have g : physical v.job.1 (fun _ => 0) x.val = none := by rw [f]; rfl
  obtain ⟨y,j⟩ := Motor.along (Controller.move v.job.2) (Controller.send v.job.2) v.returns a
  rw [Motor.closed _ _ _ p g,Script.result,t] at y
  rw [Motor.closed _ _ _ p g,Script.history,t] at j
  exact ⟨n,r,m,z,q,l,x,L,b,f,a,c,h,d,
    y.trans ((Finish.trace _ _).result o),j⟩

variable {r : Receipt v.job.1}

theorem Executed.answers (a : v.Executed o n r) :
    Aperture.Failure.Bad (test v.job.1.code) o n ∧
    ledger r.tape = sample o (n+2) ∧
    v.recover (v.slot.doneAt r) = some (v.residual r) ∧
    v.main.result o = ((v.slot.doneAt r).result,some (v.residual r).result) ∧
    (v.slot.doneAt r).result.audit k i.goal = true ∧
    (v.residual r).result.audit k (v.job.2.boundary (sample o (n+2))) = true := by
  obtain ⟨_,_,_,_,_,_,b,_,_,_,_,d,e,_⟩ := a
  exact ⟨b.boundary.bad,d.seenAll,v.printed d,e,(v.slot.doneAt r).audited,v.audited d⟩

theorem Executed.queries (a : v.Executed o n r) :
    (replies (v.main.history o)).reverse = sample o (n+2) := by
  obtain ⟨m,z,_,_,x,L,_,f,b,_,_,d,_,t⟩ := a
  have j := Motor.recorded (WOEditor.Direct.Terminal.reached (m:=0) (s:=v.job.1) (o:=o)
    (u':=(Motor.start v.job.1).val) rfl) b
  have c : x.saved = z.saved := by rw [Motor.saved,f]
  rw [c,show ledger (Motor.start v.job.1).saved = [] from rfl,List.append_nil] at j
  have l : replies (((v.last r).code ()).history o) = [] :=
    (Finish.trace _ _).replies_eq o
  rw [t,replies,List.filterMap_append]
  change (replies L ++ replies (((v.last r).code ()).history o)).reverse = _
  rw [l,List.append_nil,←j,←d.same,d.seenAll]

theorem chronological (v : Window i) (o : Stream) :
    consecutive 0 (replies (v.main.history o)) := by
  obtain ⟨n,r,a⟩ := v.execute o
  rw [← List.reverse_reverse (replies _),a.queries]
  exact ordered _

#print axioms execute
#print axioms Executed.answers
#print axioms Executed.queries
#print axioms chronological
end StockSponsor.Live.Gentzen.Window
