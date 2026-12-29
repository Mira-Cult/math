import OperationalController.Physical.MotorCore
/-! Original generic suspended Motor driver and lockstep replay. No
ordinary normalizer is needed: continuations are genuine Script routes. -/
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen
structure Route (g : Nat) (E A : Type) (d : Nat) where
  root : Mark g
  lower : root.width < d
  code : Unit → Script g E A root


end StockSponsor.Live.Gentzen
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen.Motor
open Aperture
open WOEditor.Direct (Source)
open WOEditor.Direct.Terminal (asks Plays)
open WOEditor.Direct.Terminal renaming advance → physical
open Descent (Stream)

variable {k : Nat} {s : Source k} {x y : Motor s} {o : Stream}
  {E A : Type}

local instance : WellFoundedRelation (Motor s) where
  rel := InvImage (Levels.Widths.widths (k-2)).lt (fun x : Motor s => x.mark.localCode)
  wf := InvImage.wf _ (Levels.Widths.widths (k-2)).wf

variable (change : Motor s → Motor s → E) (leave : Motor s → E)
  (cont : Motor s → Route (k-2) E A 2)

theorem down {j : Nat} (a : asks x.val = some j) (n : Nat) :
    (x.answer a n).mark.Lower x.mark := drops (answered a (fun _ => n))

theorem nextDown {z : WOEditor.Direct.Terminal.State s}
    (h : physical s o x.val = some z) : (x.move h).mark.Lower x.mark :=
  drops (y := x.move h) h

def drive (x : Motor s) : Script (k-2) E A x.mark :=
  match a : asks x.val with
  | some j =>
    .ask j (fun n => change x (x.answer a n)) (fun n => (x.answer a n).mark)
      (down a) (fun n => drive (x.answer a n))
  | none =>
    match b : physical s (fun _ => 0) x.val with
    | some _ => .tick (change x (x.move b)) (nextDown b) (fun _ => drive (x.move b))
    | none => .tick (leave x) (Mark.lower (Nat.lt_of_lt_of_le (cont x).lower x.reserve))
        (cont x).code
termination_by x
decreasing_by
  · exact (Mark.within _ _).mp (down a _)
  · exact (Mark.within _ _).mp (nextDown b)

theorem request {j : Nat} (a : asks x.val = some j) :
    drive change leave cont x =
      .ask j (fun n => change x (x.answer a n)) (fun n => (x.answer a n).mark)
        (down a) (fun n => drive change leave cont (x.answer a n)) := by
  rw [drive]
  split
  · rename_i e
    cases Option.some.inj (a.symm.trans e)
    rfl
  · rename_i q
    cases a.symm.trans q

theorem progress (a : asks x.val = none) (b : physical s (fun _ => 0) x.val = some y.val) :
    drive change leave cont x =
      .tick (change x y) (drops b) (fun _ => drive change leave cont y) := by
  rw [drive]
  split
  · rename_i q
    cases a.symm.trans q
  split
  · rename_i z e
    have eq : x.move e = y := ext (Option.some.inj (e.symm.trans b))
    subst y
    rfl
  · rename_i q
    cases b.symm.trans q

theorem closed (a : asks x.val = none) (b : physical s (fun _ => 0) x.val = none) :
    drive change leave cont x =
      .tick (leave x) (Mark.lower (Nat.lt_of_lt_of_le (cont x).lower x.reserve))
        (cont x).code := by
  rw [drive]
  split
  · rename_i q
    cases a.symm.trans q
  split
  · rename_i q
    cases b.symm.trans q
  rfl

#print axioms drive
#print axioms request
#print axioms progress
end StockSponsor.Live.Gentzen.Motor

set_option autoImplicit false
namespace StockSponsor.Live.Gentzen.Motor
open Aperture
open WOEditor.Direct (Source)
open WOEditor.Direct.Terminal (asks Plays state)
open WOEditor.Direct.Terminal renaming advance → physical
open Descent (Stream)

variable {k : Nat} {s : Source k} {x y : Motor s} {o : Stream}
  {E A : Type}

variable (change : Motor s → Motor s → E) (leave : Motor s → E)
  (cont : Motor s → Route (k-2) E A 2)

theorem reads (quiet : ∀ u, ((cont u).code ()).reads = .leaf)
    {a b : Tree Nat} {z : WOEditor.Direct.Terminal.State s} (p : Plays s z a b)
    (x : Motor s) (h : x.val = z) : (drive change leave cont x).reads = a := by
  induction p generalizing x with
  | stop output endAt =>
    subst_vars
    have w : asks x.val = none := by
      generalize x.val = t at output ⊢
      cases t with
      | work => rfl
      | reader => contradiction
    rw [closed change leave cont w (endAt _)]
    exact quiet x
  | silent a e _ ih =>
    subst_vars
    let y := x.move (e (fun _ => 0))
    rw [progress change leave cont a (y := y) (e _)]
    exact ih y rfl
  | @get _ j z _ _ a e _ ih =>
    subst_vars
    rw [request change leave cont a]
    apply congrArg Tree.node
    funext n
    exact ih n _ (Option.some.inj ((answered a (fun _ => n)).symm.trans (e _)))

def record (o : Stream) (x y : Motor s) : Entry (k-2) E :=
  ⟨x.mark,change x y,(asks x.val).map fun j => (j,o j),y.mark⟩

inductive Replay (o : Stream) :
    Motor s → List (Entry (k-2) E) → Motor s → Prop where
  | nil (x : Motor s) : Replay o x [] x
  | cons {x y z : Motor s} {l : List (Entry (k-2) E)} :
      physical s o x.val = some y.val → Replay o y l z →
      Replay o x (record change o x y :: l) z

theorem one (e : physical s o x.val = some y.val) :
    (drive change leave cont x).result o = (drive change leave cont y).result o ∧
    (drive change leave cont x).history o =
      record change o x y :: (drive change leave cont y).history o := by
  cases a : asks x.val with
  | none =>
    have b := (idle a o).symm.trans e
    rw [progress change leave cont a (y := y) b,record,a]
    exact ⟨rfl,rfl⟩
  | some j =>
    have b : x.answer a (o j) = y := ext (Option.some.inj ((answered a o).symm.trans e))
    subst y
    rw [request change leave cont a,record,a]
    exact ⟨rfl,rfl⟩

theorem along {l : List (Entry (k-2) E)} (h : Replay change o x l y) :
    (drive change leave cont x).result o = (drive change leave cont y).result o ∧
    (drive change leave cont x).history o = l ++ (drive change leave cont y).history o := by
  induction h with
  | nil => exact ⟨rfl,rfl⟩
  | @cons x y z l e _ ih =>
    have v := one change leave cont (x:=x) (y:=y) e
    exact ⟨v.1.trans ih.1,v.2.trans (congrArg (List.cons _) ih.2)⟩

theorem segment {n : Nat} {u : WOEditor.Direct.Terminal.State s} (e : state s o n = some u) :
    ∃ y : Motor s, ∃ l, y.val = u ∧ Replay change o (start s) l y ∧ l.length = n := by
  have a : ∀ {x y : Motor s} {l}, Replay change o x l y →
      ∀ u, physical s o y.val = some u → ∃ z : Motor s, ∃ r,
        z.val = u ∧ Replay change o x r z ∧ r.length = l.length+1 := by
    intro x y l h
    induction h with
    | nil x =>
      intro u p
      exact ⟨x.move p,_,rfl,.cons (y := x.move p) p (.nil _),rfl⟩
    | cons p _ ih =>
      intro u e
      obtain ⟨z,r,b,w,j⟩ := ih u e
      exact ⟨z,_,b,.cons p w,congrArg Nat.succ j⟩
  induction n generalizing u with
  | zero => cases e; exact ⟨_,_,rfl,.nil _,rfl⟩
  | succ n ih =>
    rw [state,Option.bind_eq_some_iff] at e
    obtain ⟨v,e,b⟩ := e
    obtain ⟨y,l,rfl,h,j⟩ := ih e
    rw [←j]
    exact a h _ b

#print axioms reads
#print axioms along
#print axioms segment
end StockSponsor.Live.Gentzen.Motor
