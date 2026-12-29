import OperationalController.Physical.NormalizerRun
/-! Exact ordinary normalization as a suspended paid subroutine. -/
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen
open RichGentzen
open StockLazyShellLocal (canonicalRoot)
open Aperture.Descent (Stream)

namespace Input
variable {k : Nat} (i : Input k)
abbrev Sheet := Page i.root i.root.context.length (canonicalRoot i.root i.sequent)
abbrev Command := Event i.root i.root.context.length
def fundsAt (p : i.Sheet) := funds i.high p

/-- The prefix proof is erased at runtime. In particular the generic
continuation receives the output of this reduction, not a second run. -/
structure Board where
  sheet : i.Sheet
  reached : ∃ es, Trace i.high (start i.handle) es sheet

variable {i}

namespace Board

def first (i : Input k) : i.Board := ⟨start i.handle,[],.nil _⟩

theorem backed (x : i.Board) : Backed (i.fundsAt x.sheet).queue :=
  x.reached.elim fun _ h => h.covered (seated_backed i.high i.handle)

def rank (x : i.Board) (d : Nat) := Mark.dial (k-2) d (i.fundsAt x.sheet) x.backed

def turn (x : i.Board) (z : i.Command) (e : x.sheet.first = some z) : i.Board :=
  ⟨revise i.high x.sheet z.1,by
    obtain ⟨es,a⟩ := x.reached
    exact ⟨es++[z],a.append (.one e)⟩⟩

theorem lower (x : i.Board) (d : Nat) {z : i.Command} (e : x.sheet.first = some z) :
    ((x.turn z e).rank d).Lower (x.rank d) :=
  Mark.spend _ _ _ _ (decreases i.high e)

theorem exact (x : i.Board) {z : i.Command} (e : x.sheet.first = some z) :
    let y := x.turn z e
    Wallet.balance ⟨(i.fundsAt x.sheet).queue,x.backed⟩ =
      Wallet.balance ⟨(i.fundsAt y.sheet).queue,y.backed⟩ + costSteps i.high z.2.2 ∧
      (costSteps i.high z.2.2 = 0 →
        (i.fundsAt y.sheet).debt < (i.fundsAt x.sheet).debt) :=
  ⟨Wallet.paid x.backed (one_dial i.high e).1,(one_dial i.high e).2⟩

def print (x : i.Board) (e : x.sheet.first = none) : {t : Tree // t = i.result} :=
  ⟨(x.sheet.finish (well_iff.mp i.handle.sorted) (x.sheet.closed.mp e)).val,by
    obtain ⟨_,h⟩ := x.reached
    let u := run i.high i.handle
    have a := (trace_unique h u.actual (x.sheet.closed.mp e) u.closed).2
    unfold result output
    dsimp only
    generalize x.sheet.closed.mp e = p
    revert p
    rw [a]
    intro _
    rfl⟩

instance : WellFoundedRelation i.Board where
  rel := InvImage Falls (fun x : i.Board => i.fundsAt x.sheet)
  wf := ⟨fun x => InvImage.accessible _ (funded_wf _ x.backed)⟩

variable {E A : Type} {d : Nat}

/-- One tick per selected Live command, then a single delivery. -/
def play (visit : i.Command → E) (deliver : Tree → E)
    (cont : {t : Tree // t = i.result} → Route (k-2) E A d)
    (x : i.Board) : Script (k-2) E A (x.rank d) :=
  match e : x.sheet.first with
  | none =>
    let out := x.print e
    let tail := cont out
    .tick (deliver out.val) (Mark.lower (x := x.rank d) (y := tail.root) tail.lower) tail.code
  | some z => .tick (visit z) (x.lower d e) (fun _ => play visit deliver cont (x.turn z e))
termination_by x
decreasing_by exact decreases i.high e

#print axioms exact
#print axioms print
#print axioms play
end Board
end Input
end StockSponsor.Live.Gentzen

set_option autoImplicit false
namespace StockSponsor.Live.Gentzen
open Aperture.Descent (Stream)

namespace Script
variable {g : Nat} {E A : Type}

inductive Front : {m n : Mark g} →
    Script g E A m → List E → Script g E A n → Prop where
  | nil {m : Mark g} (r : Script g E A m) : Front r [] r
  | cons {m n j : Mark g} {h : n.Lower m} {e : E} {es : List E}
      {r : Unit → Script g E A n} {t : Script g E A j} :
      Front (r ()) es t → Front (.tick e h r) (e::es) t

variable {m n : Mark g} {r : Script g E A m} {t : Script g E A n} {es : List E}

theorem Front.reads (h : Front r es t) : Script.reads r = Script.reads t := by
  induction h with
  | nil => rfl
  | cons _ ih => exact ih

theorem Front.result (h : Front r es t) (o : Stream) :
    Script.result o r = Script.result o t := by
  induction h with
  | nil => rfl
  | cons _ ih => exact ih

theorem Front.actions (h : Front r es t) (o : Stream) :
    (history o r).map Entry.action = es ++ (history o t).map Entry.action := by
  induction h with
  | nil => rfl
  | cons _ ih => exact congrArg (List.cons _) ih

theorem Front.size (h : Front r es t) (o : Stream) :
    (history o r).length = es.length + (history o t).length := by
  have a := congrArg List.length (h.actions o)
  simpa only [List.length_map,List.length_append] using a

end Script

namespace Input
variable {k : Nat} {i : Input k} {E A : Type} {d : Nat}
open RichGentzen

def resume (i : Input k) (cont : {t : Tree // t = i.result} → Route (k-2) E A d) :=
  cont ⟨i.result,rfl⟩

private theorem delivered (deliver : Tree → E)
    (cont : {t : Tree // t = i.result} → Route (k-2) E A d)
    {m : Mark (k-2)} (a : {t : Tree // t = i.result}) (h : (cont a).root.Lower m) :
    Script.Front (.tick (deliver a.val) h (cont a).code) [deliver i.result]
      ((i.resume cont).code ()) := by
  have eq : a = ⟨i.result,rfl⟩ := Subtype.ext a.property
  subst a
  exact .cons (.nil _)

theorem Board.follows (visit : i.Command → E) (deliver : Tree → E)
    (cont : {t : Tree // t = i.result} → Route (k-2) E A d)
    {p q : i.Sheet} {es : List i.Command} (a : Trace i.high p es q)
    (reach : ∃ xs, Trace i.high (start i.handle) xs p) (endAt : q.todo = []) :
    Script.Front (play visit deliver cont ⟨p,reach⟩)
      (es.map visit ++ [deliver i.result]) ((i.resume cont).code ()) := by
  induction a with
  | nil p =>
    let b : i.Board := ⟨p,reach⟩
    have e := p.closed.mpr endAt
    rw [play]
    split
    · exact delivered deliver cont (b.print e) (Mark.lower (x := b.rank d) (y := (cont (b.print e)).root) (cont (b.print e)).lower)
    · rename_i h
      exact False.elim (by cases e.symm.trans h)
  | @cons p q j x es e a ih =>
    rw [play]
    split
    · rename_i h
      exact False.elim (by cases e.symm.trans h)
    · rename_i z h
      cases Option.some.inj (e.symm.trans h)
      exact .cons (ih _ endAt)

theorem front (visit : i.Command → E) (deliver : Tree → E)
    (cont : {t : Tree // t = i.result} → Route (k-2) E A d) :
    Script.Front (Board.play visit deliver cont (Board.first i))
      ((run i.high i.handle).log.map visit ++ [deliver i.result]) ((i.resume cont).code ()) :=
  Board.follows _ _ _ (run i.high i.handle).actual _ (run i.high i.handle).closed

theorem bill (i : Input k) :
    Wallet.balance ⟨(i.fundsAt (Board.first i).sheet).queue,(Board.first i).backed⟩ =
      ((run i.high i.handle).log.map (fun z => costSteps i.high z.2.2)).sum := by
  have t := (run i.high i.handle).actual.paid
  have c := (run i.high i.handle).closed
  unfold funds at t
  rw [c] at t
  exact Wallet.exact_spend _ t

#print axioms front
#print axioms bill
end Input
end StockSponsor.Live.Gentzen

namespace StockSponsor.Live.Gentzen
structure Scale (g : Nat) where
  label : Nat → Nat → Mark g
  exact : ∀ a b m n, (label a b).Lower (label m n) ↔ a < m ∨ a = m ∧ b < n

namespace Scale
variable {g : Nat}

def base (g d : Nat) : Scale g :=
  ⟨Mark.coins g d,fun _ _ _ _ => Mark.smaller⟩

def Between (s : Scale g) (lo hi : Mark g) :=
  ∀ a b, lo.Lower (s.label a b) ∧ (s.label a b).Lower hi

end Scale


end StockSponsor.Live.Gentzen
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen
open RichGentzen
variable {k g : Nat} {i : Input k} {E A : Type}

structure Range (g : Nat) (m : Mark g) where
  scale : Scale g
  above : ∀ a b, m.Lower (scale.label a b)

variable {m : Mark (k-2)}
namespace Input.Board
variable (s : Range (k-2) m)

def wages (x : i.Board) := Wallet.balance ⟨(i.fundsAt x.sheet).queue,x.backed⟩
def debt (x : i.Board) := (i.fundsAt x.sheet).debt
def price (x : i.Board) (s : Range (k-2) m) := s.scale.label x.wages x.debt

theorem less (x : i.Board) {z : i.Command} (h : x.sheet.first = some z) :
    ((x.turn z h).price s).Lower (x.price s) := by
  rw [price,price,s.scale.exact]
  have p : x.wages = (x.turn z h).wages + costSteps i.high z.2.2 := (x.exact h).1
  by_cases e : costSteps i.high z.2.2 = 0
  · exact .inr ⟨by omega,(x.exact h).2 e⟩
  · exact .inl (by omega)

theorem paidOut (x : i.Board) (h : x.sheet.first = none) : x.wages = 0 := by
  have a : (i.fundsAt x.sheet).queue = [] := by
    unfold fundsAt funds
    rw [x.sheet.closed.mp h]
    rfl
  apply Wallet.exact_spend
  rw [a]
  exact .nil _

variable (visit : i.Command → E) (give : Tree → E)
  (cont : {t : Tree // t = i.result} → Unit → Script (k-2) E A m)

def serve (x : i.Board) : Script (k-2) E A (x.price s) :=
  match e : x.sheet.first with
  | none =>
    let out := x.print e
    .tick (give out.val) (s.above x.wages x.debt) (cont out)
  | some z => .tick (visit z) (x.less s e) (fun _ => serve (x.turn z e))
termination_by x
decreasing_by exact decreases i.high e

theorem followsServe {p q : i.Sheet} {es : List i.Command}
    (a : Trace i.high p es q) (reach : ∃ xs, Trace i.high (start i.handle) xs p)
    (endAt : q.todo = []) :
    Script.Front (serve s visit give cont ⟨p,reach⟩)
      (es.map visit ++ [give i.result]) (cont ⟨i.result,rfl⟩ ()) := by
  induction a with
  | nil p =>
    let b : i.Board := ⟨p,reach⟩
    have e := p.closed.mpr endAt
    rw [serve]
    split
    · rename_i h
      have w : b.print e = ⟨i.result,rfl⟩ := Subtype.ext (b.print e).property
      change Script.Front (.tick (give (b.print e).val) (s.above b.wages b.debt)
        (cont (b.print e))) [give i.result] _
      rw [w]
      exact .cons (.nil _)
    · rename_i h
      exact False.elim (by cases e.symm.trans h)
  | @cons p q j x es e a ih =>
    rw [serve]
    split
    · rename_i h
      exact False.elim (by cases e.symm.trans h)
    · rename_i z h
      cases Option.some.inj (e.symm.trans h)
      exact .cons (ih _ endAt)

theorem cycle : Script.Front (serve s visit give cont (first i))
    ((run i.high i.handle).log.map visit ++ [give i.result]) (cont ⟨i.result,rfl⟩ ()) :=
  followsServe s visit give cont (run i.high i.handle).actual _ (run i.high i.handle).closed

#print axioms less
#print axioms paidOut
#print axioms serve
#print axioms cycle
end Input.Board
end StockSponsor.Live.Gentzen
