import OperationalController.Physical.PublicationAlias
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

theorem finalAudit (a : v.Executed o n r) :
    (f.finalProof v r).audit k (Dock.goal i v.job.1.code (f.archive r.tape)) = true ∧
    cuts (f.finalProof v r) = 0 ∧
    (f.publication v r).audit k
      (Cover.boundary (reserve i) v.job.1.code (sample o (n+2))) = true := by
  have q := f.saved r.tape
  have g := Dock.checked a q (internalized r.arithmetic.audited)
  have h : cuts (f.finalProof v r) = 0 := by
    rw [finalProof,Dock.count,q.2,Printed.clear]
  refine ⟨g,h,?_⟩
  rw [←f.publication_eq a]
  exact f.outputChecked a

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

theorem executed (a : v.Executed o n r) :
    (f.machine v).result o = ((v.slot.doneAt r).result,some (f.publication v r)) ∧
    (f.machine v).terminal o = Forge.place _ 0 ∧
    f.actions v o = f.expand (v.pilot.history o) [] ++ f.finishLog v r ∧
    (Gentzen.replies (f.log v o)).reverse = sample o (n+2) := by
  have q := f.executedActual a
  rw [f.publication_eq a] at q
  exact q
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
variable  {o : Stream} {A : Type} {d : Input k} {v : Window d}
  {r : Receipt v.job.1}
abbrev Place := Br × CutTree
abbrev Desk := Place × Option Place

def seat (s : Phase) (C : Br) (t : CutTree) (other : Place) : Desk :=
  match s with
  | .response => ((C,t),none)
  | .main => (other,some (C,t))
  | .arithmetic => ((C,t),some other)

def Accepted (k : Nat) (d : Desk) :=
  d.1.2.audit k d.1.1 = true ∧ ∀ a, d.2 = some a → a.2.audit k a.1 = true

def Done (d : Desk) :=
  cuts d.1.2 = 0 ∧ ∀ a, d.2 = some a → cuts a.2 = 0
variable {s : Phase} {z : Place} {l : List (Event k)} {a b c : Desk}

inductive Turn (k : Nat) : Desk → Event k → Desk → Prop where
  | physical (d : Desk) (e : Op k) : Turn k d (.physical e) d
  | launch (e : Op k) {C D : Br} {u t : CutTree} (q : Zipper)
      (clear : cuts u = 0) (old : Zipper.put q u = t) (site : Zipper.goal q D = C)
      (h : t.audit k D = true) :
      Turn k ((C,u),none) (.launch e u t) ((D,t),none)
  | edit (s : Phase) (z : Place) {C : Br} (a : Move k) (g : a.atGoal C) :
      Turn k (seat s C a.src z) (.edit s a) (seat s C a.dst z)
  | close (s : Phase) (z : Place) (C : Br) (t : CutTree) (clear : cuts t = 0) :
      Turn k (seat s C t z) (.close s t) (seat s C t z)
  | begin (j : Input k) (u : CutTree) (C : Br) (clear : cuts u = 0) :
      Turn k ((C,u),none) (.begin j u (Input.Board.first j).view)
        ((C,u),some (j.goal,(Input.Board.first j).view))
  | join (j : Input k) {C D : Br} {u t : CutTree} (z : Place) (q q' : Zipper)
      (clear : cuts u = 0) (ready : cuts z.2 = 0)
      (old : Zipper.put q u = t) (site : Zipper.goal q D = C)
      (new : Zipper.put q' (Input.Board.first j).view = t) (task : Zipper.goal q' D = j.goal)
      (h : t.audit k D = true) :
      Turn k ((C,u),some z) (.join j u t) ((D,t),some z)
  | write (d : Desk) (h : Done d) (e : Forge.Event k) : Turn k d (.write e) d

theorem Turn.keeps {e : Event k} (h : Turn k a e b) (v : Accepted k a) :
    Accepted k b := by
  cases h with
  | physical | close | write => exact v
  | launch => exact ⟨by assumption,by intros; contradiction⟩
  | join => exact ⟨by assumption,v.2⟩
  | begin j =>
    refine ⟨v.1,?_⟩
    intro _ a
    cases a
    exact (Input.Board.first j).audited
  | edit s z m g =>
    cases s with
    | response | arithmetic => exact ⟨m.preserves g v.1,v.2⟩
    | main =>
      refine ⟨v.1,?_⟩
      intro _ a
      cases a
      exact m.preserves g (v.2 _ rfl)

inductive Run (k : Nat) : Desk → List (Event k) → Desk → Prop where
  | nil (a : Desk) : Run k a [] a
  | step {a b c : Desk} {e : Event k} {l : List (Event k)} (h : Turn k a e b) (next : Run k b l c) : Run k a (e::l) c

namespace Run

theorem append {r : List (Event k)} (h : Run k a l b) (g : Run k b r c) :
    Run k a (l++r) c := by
  induction h with
  | nil => exact g
  | step h _ ih => exact .step h (ih g)

theorem preserves (h : Run k a l b) (v : Accepted k a) : Accepted k b := by
  induction h with
  | nil => exact v
  | step h _ ih => exact ih (h.keeps v)

theorem each {r : List (Event k)} (h : Run k a (l++r) b) (v : Accepted k a) :
    ∃ c, Run k a l c ∧ Accepted k c ∧ Run k c r b := by
  induction l generalizing a with
  | nil => exact ⟨a,.nil _,v,h⟩
  | cons _ _ ih =>
    rw [List.cons_append] at h
    cases h with
    | step d e =>
      obtain ⟨c,q,g,y⟩ := ih e (d.keeps v)
      exact ⟨c,.step d q,g,y⟩

theorem path {l : List (Move k)} (s : Phase) (z : Place) (h : Chain k C t l u) :
    Run k (seat s C t z) (l.map (Event.edit s)) (seat s C u z) := by
  induction h with
  | nil => exact .nil _
  | cons a g _ ih => exact .step (.edit s z a g) ih

#print axioms Turn.keeps
#print axioms append
#print axioms each
#print axioms path
end Run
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
variable  {o : Stream} {A : Type} {d : Input k} {v : Window d}
  {r : Receipt v.job.1}
namespace Strategy
variable (f : Strategy i)

def before (w : List Nat) : Desk := ((page i w,f.archive w),none)

theorem delivered (w : List Nat) (x : Nat) :
    Run k ((page i (x::w),f.onset w x),none) (f.block w x) (f.before (x::w)) := by
  let z := (i.goal,(f.pick w x).start)
  exact (Run.path .response z (f.reduction w x)).append
    (.step (.close .response z _ _ (f.saved _).2) (.nil _))

theorem reader (l : Controller.Log k) (w : List Nat) :
    Run k (f.before w) (f.expand l w) (f.before (tape l ++ w)) := by
  induction l generalizing w with
  | nil => exact .nil _
  | cons e l ih =>
    obtain ⟨m,e,_|⟨j,x⟩,b⟩ := e
    · exact .step (.physical _ e) (ih w)
    rw [expand,tape_step,List.append_assoc,List.singleton_append]
    let t := (f.pick w x).start
    have a : Zipper.goal (prior i w x t) (page i (x::w)) = page i w := by
      unfold prior Carry.old Zipper.goal
      rw [List.foldl_append,List.foldl_append,List.foldl_append]
      rfl
    exact .step (.launch e _ (f.saved w).2 (expose i w x (f.archive w) t).2 a (f.launched w x).1)
      ((f.delivered w x).append (ih _))

def first (j : Input k) (w : List Nat) : Desk :=
  ((page i w,f.archive w),some (j.goal,embed j.result))

theorem primary (w : List Nat) (j : Input k) :
    Run k (f.before w) (Dock.mainLog (f.archive w) j) (f.first j w) := by
  have b := (Plan.start j).receipt.1
  rw [(Plan.launched j).1] at b
  let z := (page i w,f.archive w)
  exact .step (.begin j _ _ (f.saved w).2) ((Run.path .main z b).append
    (.step (.close .main z _ _ (Printed.clear _)) (.nil _)))

def after (v : Window d) (r : Receipt v.job.1) : Desk :=
  ((Dock.goal i v.job.1.code (f.archive r.tape),f.finalProof v r),
   some ((v.slot.doneAt r).goal,embed (v.slot.doneAt r).result))

theorem last (a : v.Executed o n r) :
    Run k (f.first (v.slot.doneAt r) r.tape)
      (Dock.arithLog i v.job.1.code (f.archive r.tape) r.arithmetic) (f.after v r) := by
  let p := v.job.1.code
  let u := f.archive r.tape
  let t := (Input.Board.first r.arithmetic).view
  let C := Dock.goal i p u
  let z := ((v.slot.doneAt r).goal,embed (v.slot.doneAt r).result)
  have h : Saved i r.tape u := f.saved _
  have y : Zipper.goal (Dock.right i p u t) C = page i r.tape := by
    obtain ⟨g,l,_,_,_⟩ := Dock.recoverable a h
    have m := (Assignment.pair a).2.2.1
    rw [Dock.right,l,g,page,m]
    unfold Join.progress Zipper.goal
    rw [List.foldl_append]
    rfl
  have w := Dock.selected a h C
  have b := (Plan.start r.arithmetic).receipt.1
  rw [(Plan.launched _).1] at b
  conv at b => arg 2; rw [←w]
  have e := Chain.under (C:=C) (Dock.left i v.job.1.code u) b
  rw [(Dock.splice ..).1,(Dock.splice ..).1] at e
  refine .step (.join r.arithmetic z _ _ h.2 (Printed.clear _) (Dock.splice i p u t).2 y
    (Dock.splice i p u t).1 w (Dock.checked a h (Input.Board.first r.arithmetic).audited)) ?_
  have q := Run.path .arithmetic z e
  rw [List.map_map] at q
  exact q.append
    (.step (.close .arithmetic z _ _ (f.finalAudit a).2.1) (.nil _))

#print axioms reader
#print axioms primary
#print axioms last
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
variable  {o : Stream} {A : Type} {d : Input k} {v : Window d}
  {r : Receipt v.job.1}
namespace Strategy
variable (f : Strategy i)

theorem done (a : v.Executed o n r) : Done (f.after v r) := by
  refine ⟨(f.finalAudit a).2.1,?_⟩
  intro _ h
  cases h
  exact Printed.clear _

theorem writes (a : v.Executed o n r) (l : List (Forge.Event k)) :
    Run k (f.after v r) (l.map Event.write) (f.after v r) := by
  induction l with
  | nil => exact .nil _
  | cons e _ ih => exact .step (.write _ (f.done a) e) ih

theorem continuous (a : v.Executed o n r) :
    Run k (f.before []) (f.actions v o) (f.after v r) := by
  rw [(f.executed a).2.2.1,finishLog]
  have b := f.reader (v.pilot.history o) []
  rw [content a,List.append_nil] at b
  exact b.append ((f.primary r.tape (v.slot.doneAt r)).append
    ((f.last a).append (f.writes a _)))

theorem accepted (w : List Nat) : Accepted k (f.before w) :=
  ⟨(f.saved w).1,by intros; contradiction⟩

theorem each (a : v.Executed o n r) {l b : List (Event k)} (eq : f.actions v o = l ++ b) :
    ∃ c, Run k (f.before []) l c ∧ Accepted k c ∧ Run k c b (f.after v r) :=
  Run.each (eq ▸ f.continuous a) (f.accepted [])

theorem edit {y : Move k} {s : Phase} (h : Event.edit s y ∈ f.actions v o) :
    ∃ C, y.atGoal C ∧ y.src.audit k C = true ∧ y.dst.audit k C = true := by
  obtain ⟨_,_,a⟩ := v.execute o
  obtain ⟨l,b,eq⟩ := List.append_of_mem h
  obtain ⟨c,_,g,e⟩ := f.each a eq
  cases e with
  | step p _ =>
    cases p with
    | @edit _ _ C _ h =>
      refine ⟨C,h,?_⟩
      have u : y.src.audit k C = true := by
        cases s with
        | main => exact g.2 _ rfl
        | response | arithmetic => exact g.1
      exact ⟨u,y.preserves h u⟩

theorem actual {s : Phase} {y : Move k} {a b : Mark (k-2)} {z : Option (Nat × Nat)}
    (h : (⟨a,.edit s y,z,b⟩ : Entry (k-2) (Event k)) ∈ f.log v o) :
    z = none ∧ Plan.Bill a b y ∧
    (∃ C, y.atGoal C ∧ y.src.audit k C = true ∧ y.dst.audit k C = true) ∧
    (cuts y.dst < cuts y.src ↔ Printed.Drop y.job y.op) := by
  have g := f.billedAll v o _ h
  exact ⟨g.1,g.2,f.edit (List.mem_map_of_mem (f:=Entry.action) h),y.strict⟩

#print axioms continuous
#print axioms each
#print axioms actual
end Strategy
end StockSponsor.Live.Gentzen.Bare
