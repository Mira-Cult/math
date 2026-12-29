import OperationalController.Physical.AutoOutput
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen
open WOEditor.Direct (Source)
open Aperture.Descent (Stream)
variable {k n : Nat} {s : Source k} {u : Use s} {i : Input k}
  {o : Stream} {r : Receipt s}

namespace Input

def visits (i : Input k) := (run i.high i.handle).log.length
def balance (i : Input k) :=
  Wallet.balance ⟨(i.fundsAt (Board.first i).sheet).queue,(Board.first i).backed⟩

theorem amount_eq (i : Input k) (d : Nat) :
    i.amount d = Mark.coins (k-2) d i.balance (i.fundsAt (Board.first i).sheet).debt := rfl

theorem size (i : Input k) : i.actions.length = i.visits + 1 := by
  simp only [actions,List.length_append,List.length_map,visits]; rfl

end Input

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

theorem Plan.size (i : Input k) : (Plan.start i).moves.length = i.visits := by
  have h := congrArg List.length (Plan.launched i).2
  rw [List.length_append,List.length_map,Input.size] at h
  exact Nat.add_right_cancel h

namespace Event

def fee : Event k → Nat
  | .edit _ a => a.cost
  | _ => 0

def bill (l : List (Event k)) := (l.map fee).sum

theorem append (l r : List (Event k)) : bill (l++r) = bill l + bill r := by
  rw [bill,List.map_append,List.sum_append]; rfl

theorem cons (a : Event k) (l : List (Event k)) : bill (a::l) = a.fee + bill l := rfl

theorem moves (p : Phase) (l : List (Move k)) :
    bill (l.map (edit p)) = Chain.charge l ∧
    (l.map (edit p)).filterMap motor = [] := by
  constructor
  · rw [bill,List.map_map]; rfl
  · induction l with
    | nil => rfl
    | cons _ _ ih => exact ih

end Event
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
namespace Account
variable {g : Nat} {f : Strategy i} {q : Phase}

abbrev State := Option (Phase × Nat × Nat)
abbrev Record (k : Nat) := Entry (k-2) (Event k)

def credit : State → Nat
  | none => 0
  | some (_,n,_) => n

/-- A caller supplies the kind of edit, not the scale of its account.
The arithmetic account reserves the empty position for its printer. -/
def decode (p : Phase) (z : Nat) : Nat × Nat :=
  match (Aperture.KB.unpack (z+1)).reverse with
  | d::c::_ => (c,if p = .arithmetic then d-1 else d)
  | _ => (0,0)

def Reads (p : Phase) (s : Scale g) :=
  ∀ c d, decode p (s.label c d).code = (c,d)

theorem response {a b : Mark g} (h : Socket a x b) : Reads .response h.funds.scale := by
  intro c d
  rw [decode,Mark.code,Graph.index_word]
  change (match (g::a.width::(a.history ++ [x+1,c,d])).reverse with
    | i::j::_ => (j,if Phase.response = Phase.arithmetic then i-1 else i)
    | _ => (0,0)) = _
  rw [List.reverse_cons,List.reverse_cons,List.reverse_append]
  rfl

theorem main (g : Nat) : Reads .main (Dock.service g).scale := by
  intro c d
  rw [decode,Mark.code,Graph.index_word]
  rfl

theorem arithmetic (g : Nat) : Reads .arithmetic (Finish.reserve g).scale := by
  intro c d
  rw [decode,Mark.code,Graph.index_word]
  rfl

def active (p : Phase) (m : Mark g) : State := some (p,decode p m.code)

def prior (e : Record k) : State :=
  match e.action with
  | .edit p _ | .close p _ => active p e.src
  | _ => none

def next (e : Record k) : State :=
  match e.action with
  | .launch .. => active .response e.dst
  | .begin .. => active .main e.dst
  | .join .. => active .arithmetic e.dst
  | .edit p _ => active p e.dst
  | _ => none

/-- Issue value can be read from the numerical trace alone, given
the event types. Reading it does not evaluate the strategy. -/
def issue (e : Record k) : Nat :=
  match e.action with
  | .launch .. | .begin .. | .join .. => credit (next e)
  | _ => 0

#print axioms response
#print axioms main
#print axioms arithmetic
end Account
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
namespace Account
variable {g : Nat} {f : Strategy i} {q : Phase}
variable {S U V : State} {l r : List (Record k)}

def Valid (f : Strategy i) (e : Record k) : Prop :=
  match e.action with
  | .launch _ old t => ∃ w x, e.reply = some (List.length w,x) ∧
    old = f.archive w ∧ t = f.onset w x ∧
    decode .response e.dst.code = ((f.pick w x).fee,(f.pick w x).debt)
  | .begin d .. => decode .main e.dst.code = (d.balance,(Input.Board.first d).debt)
  | .join d .. => decode .arithmetic e.dst.code = (d.balance,(Input.Board.first d).debt)
  | .edit p y =>
    let s := decode p e.src.code
    let u := decode p e.dst.code
    s.1 = u.1 + y.cost ∧ y.cost ≤ 5 ∧ (y.cost = 0 → u.2 < s.2)
  | .close p _ => (decode p e.src.code).1 = 0
  | .physical _ | .write _ => True

inductive Flow (f : Strategy i) : State → List (Record k) → State → Prop where
  | nil (s) : Flow f s [] s
  | cons {e : Record k} {l s} (h : Valid f e) (tail : Flow f (next e) l s) :
      Flow f (prior e) (e::l) s

def credits (l : List (Record k)) := (l.map issue).sum
def charges (l : List (Record k)) := Event.bill (l.map Entry.action)

theorem single {e : Record k} (h : Valid f e) :
    credit (prior e) + issue e = credit (next e) + e.action.fee := by
  obtain ⟨a,x,z,b⟩ := e
  cases x <;> simp only [credit,prior,issue,next,active,Event.fee,
    Valid,Nat.zero_add,Nat.add_zero] at h ⊢
  case edit => exact h.1
  case close => exact h

namespace Flow

theorem append (h : Flow f S l U) (g : Flow f U r V) :
    Flow f S (l++r) V := by
  induction h with
  | nil => exact g
  | cons e _ ih => exact .cons e (ih g)

theorem split (h : Flow f S (l++r) V) :
    ∃ U, Flow f S l U ∧ Flow f U r V := by
  induction l generalizing S with
  | nil => exact ⟨_,.nil _,h⟩
  | cons e l ih =>
    cases h with
    | cons a b =>
      obtain ⟨s,d,g⟩ := ih b
      exact ⟨s,.cons a d,g⟩

theorem valid (h : Flow f S l U) {e : Record k} (m : e ∈ l) : Valid f e := by
  induction h with
  | nil => contradiction
  | cons b _ ih =>
    rw [List.mem_cons] at m
    exact m.elim (fun g => g.symm ▸ b) ih

theorem conservation (h : Flow f S l U) :
    credit S + credits l = credit U + charges l := by
  induction h with
  | nil => rfl
  | @cons e l u b _ ih =>
    have a := single b
    change credit (prior e) + (issue e + credits l) =
      credit u + (e.action.fee + charges l)
    omega

theorem cut (h : Flow f S (l++r) V) :
    ∃ U, Flow f S l U ∧ Flow f U r V ∧
      credit S + credits l = credit U + charges l ∧
      credit U + credits r = credit V + charges r := by
  obtain ⟨_,b,c⟩ := h.split
  exact ⟨_,b,c,b.conservation,c.conservation⟩

#print axioms single
#print axioms conservation
#print axioms cut
end Flow
end Account
end StockSponsor.Live.Gentzen.Bare
section

/-!
**Search terms** · ledger for an arbitrary interleaved reduction plan |
no debit across the splice | exact fee and quiet debt at every adjacent
pair of literal mark numerals | paid handover to the printer.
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
namespace Account
variable {g : Nat} {f : Strategy i} {q : Phase}
variable (f : Strategy i)

theorem Flow.prepend {S V : State} {e : Record k} {l : List (Record k)}
    (eq : S = prior e) (h : Valid f e) (tail : Flow f (next e) l V) :
    Flow f S (e::l) V := by
  subst S
  exact .cons h tail

theorem play (p : Plan k C t n m) (s : Range (k-2) a) (h : Reads q s.scale)
    (z : Zipper) (post : CutTree → CutTree) (cont : CutTree → Unit → Program k A a)
    (o : Stream) (g : Flow f none ((cont p.finish ()).history o) none) :
    Flow f (active q (s.scale.label n m))
      ((p.play s q z post cont).history o) none := by
  induction p with
  | @done t l d eq _ =>
    rw [Plan.play,Plan.dispatch,Script.history]
    refine Flow.prepend _ ?_ ?_ ?tail
    · rfl
    case tail => exact g
    change (decode q (s.scale.label l d).code).1 = 0
    rw [h]
    exact eq
  | @step y _ l d r e pay less resume ih =>
    rw [Plan.play,Plan.dispatch,Script.history]
    refine Flow.prepend _ ?_ ?_ ?tail
    · rfl
    case tail => exact ih () g
    change (decode q (s.scale.label l d).code).1 =
      (decode q (s.scale.label r e).code).1 + y.cost ∧ y.cost ≤ 5 ∧
      (y.cost = 0 → (decode q (s.scale.label r e).code).2 <
        (decode q (s.scale.label l d).code).2)
    rw [h,h]
    exact ⟨pay,costBound ..,less⟩

theorem write (o : Stream) (p : Script (k-2) (Forge.Event k) A a) :
    Flow f none ((p.relabel Event.write).history o) none := by
  induction p with
  | stop => exact .nil _
  | tick _ _ _ ih =>
    rw [Script.relabel,Script.history]
    refine Flow.prepend _ ?_ ?_ ?_
    · rfl
    · trivial
    · exact ih ()
  | ask _ _ _ _ _ ih =>
    rw [Script.relabel,Script.history]
    refine Flow.prepend _ ?_ ?_ ?_
    · rfl
    · trivial
    · exact ih _

theorem suffix (o : Stream) (p : Aperture.Bridge.PR 2) (u : CutTree)
    (j : Input k) (b : Option (Input k)) :
    Flow f none ((Dock.suffix i p u j b).history o) none := by
  simp only [Dock.suffix,Script.history]
  refine Flow.prepend _ ?_ ?_ ?_
  · rfl
  · exact main _ _ _
  · refine play _ _ _ (main _) _ _ _ _ ?_
    cases b with
    | none => exact .nil _
    | some d =>
      simp only [Dock.solve,Dock.arithmetic,Script.history]
      refine Flow.prepend _ ?_ ?_ ?_
      · rfl
      · exact arithmetic _ _ _
      · refine play _ _ _ (arithmetic _) _ _ _ _ ?_
        exact write ..

#print axioms play
#print axioms write
#print axioms suffix
end Account
end StockSponsor.Live.Gentzen.Bare

end

