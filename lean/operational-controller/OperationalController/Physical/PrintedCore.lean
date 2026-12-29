import OperationalController.Physical.WindowExecution
import OperationalController.Physical.DisplayChain
/-! Exact original whole displayed proof at each ordinary command. -/
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen
open Z3Source RichGentzen Signed
open RichGentzen.Internal (CutTree)
open StockLogicalBase (embed)
theorem Input.internal {k : Nat} (i : Input k)
    (t : StockReadyAll.SourceTree i.root.context.length
      (StockLazyShellLocal.canonicalRoot i.root i.sequent)) :
    t.erase.audit k i.goal = true := by
  have a := t.erase_audit i.handle.sorted
  simp only [StockLazyShellLocal.canonicalRoot, StockLazyShellLocal.bracketApp,
    StockLazyShellLocal.bracket_stamp, i.len] at a
  exact a

theorem internalized {k : Nat} {t : Tree} {C : Br} (h : t.audit k C = true) :
    (embed t).audit k C = true := by
  rw [CutTree.audit,StockLogicalBase.embed_check]
  exact h


namespace Input
variable {k : Nat}
theorem tracked (i : Input k) :
    let a := run i.high i.handle
    ∃ u, Display.Chain i.high (start i.handle) (Eager.input i.high i.handle)
      a.log a.result u ∧ u.erase = StockLogicalBase.embed i.result :=
  Display.actual i.high i.handle


end Input
end StockSponsor.Live.Gentzen
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen.Printed
open RichGentzen StockIndexedCutTree
open RichGentzen.Internal (CutTree)
open StockLogicalBase (embed)
open StockReadyAll (SourceTree)
open RichGentzen
open RichGentzen.Internal (CutTree)
open StockLogicalBase (embed)
open Display (Shows Legal readback)
variable {k : Nat} {C D F : Frame} {hk : 1 < k}

def safe : {C : Frame} → Eager.Board k C → Prop
  | _, .port c => Legal c
  | _, .leaf _ => True
  | _, .wrap _ b => safe b
  | _, .fork _ b c => safe b ∧ safe c

def one (l : Link k C D) (t : CutTree) : CutTree :=
  match l with
  | .pass => t
  | .andT a b .. => .andT a b t
  | .fresh s a n .. => .fresh s a n t
  | .betaT s a x .. => .betaT s a x t
  | .betaF s a x .. => .betaF s a x t
  | .notT a .. => .notT a t
  | .notF a .. => .notF a t
  | .allT s a x .. => .allT s a x t

def two (l : Fork C D F) (t u : CutTree) : CutTree :=
  match l with
  | .andF a b .. => .andF a b t u

def paint (hk : 1 < k) : {C : Frame} → (b : Eager.Board k C) → safe b → CutTree
  | _, .port c, h => (readback hk c h).erase
  | _, .leaf l, _ => embed l.plug
  | _, .wrap l b, h => one l (paint hk b h)
  | _, .fork l b c, h => two l (paint hk b h.1) (paint hk c h.2)

variable {b : Eager.Board k C} {t : SourceTree k C}

theorem legal (h : Display.Shows hk b t) : safe b := by
  induction h with
  | pending _ v => exact v
  | closed => trivial
  | unary _ _ ih => exact ih
  | binary _ _ _ ih jh => exact ⟨ih,jh⟩

theorem painted (h : Display.Shows hk b t) : paint hk b (legal h) = t.erase := by
  induction h with
  | pending => rfl
  | closed _ h => exact h.symm
  | unary l _ ih =>
    rw [paint,ih]
    cases l <;> rfl
  | binary l _ _ ih jh =>
    rw [paint,ih,jh]
    cases l <;> rfl

end Printed

namespace Input.Board
variable {k : Nat} {i : Input k} (x : i.Board)

theorem validDisplay : Printed.safe (Eager.board i.high x.sheet) := by
  obtain ⟨_,v⟩ := x.reached
  obtain ⟨_,h⟩ := Display.trace (RichGentzen.well_iff.mp i.handle.sorted) v
    (Display.launch_shows i.high i.handle)
  exact Printed.legal h.reduction.last

def view := Printed.paint i.high (Eager.board i.high x.sheet) x.validDisplay

theorem audited : x.view.audit k i.goal = true := by
  obtain ⟨_,v⟩ := x.reached
  obtain ⟨t,h⟩ := Display.trace (RichGentzen.well_iff.mp i.handle.sorted) v
    (Display.launch_shows i.high i.handle)
  rw [view, Printed.painted h.reduction.last]
  exact i.internal t

#print axioms Printed.painted
#print axioms view
#print axioms audited
end Input.Board
end StockSponsor.Live.Gentzen

namespace StockSponsor.Live.Gentzen
open StockReadyAll (SourceTree)
open RichGentzen
open RichGentzen.Internal (CutTree)
open StockLogicalBase (embed)
variable {k : Nat} {i : Input k}
namespace Printed
def Alters (i : Input k) (z : i.Command) :=
  ∃ (p q : i.Sheet), ∃ t u, Display.Exact i.high p t z q u ∧ t.erase ≠ u.erase

theorem situated {z : i.Command} (x : i.Board) (e : x.sheet.first = some z) :
    ∃ t u, Display.Exact i.high x.sheet t z (revise i.high x.sheet z.1) u := by
  obtain ⟨_,v⟩ := x.reached
  have w := RichGentzen.well_iff.mp i.handle.sorted
  obtain ⟨_,h⟩ := Display.trace w v (Display.launch_shows i.high i.handle)
  exact ⟨_,Display.selectOne w h.reduction.last e⟩

def cuts : CutTree → Nat
  | .notT _ t | .notF _ t | .andT _ _ t | .allT _ _ _ t | .fresh _ _ _ t
  | .betaT _ _ _ t | .betaF _ _ _ t | .thin _ t => cuts t
  | .andF _ _ p q => cuts p + cuts q
  | .cut _ p q => cuts p + cuts q + 1
  | _ => 0

theorem clear (t : Tree) : cuts (embed t) = 0 := by
  induction t <;> simp only [embed,cuts, *,Nat.add_zero]

def Drop (i : Input k) (z : i.Command) :=
  ∃ (p q : i.Sheet), ∃ t u, Display.Exact i.high p t z q u ∧ cuts u.erase < cuts t.erase

theorem drop_change {z : i.Command} (h : Drop i z) : Alters i z := by
  obtain ⟨p,q,t,u,a,b⟩ := h
  exact ⟨p,q,t,u,a,fun e => (Nat.ne_of_lt b) (congrArg cuts e.symm)⟩


end Printed
end StockSponsor.Live.Gentzen
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen.Printed
open StockIndexedCutTree StockReadyAll RichGentzen
open StockTheoryLeafEnvelope (Root)
open RichGentzen.Internal (CutTree)
open StockLogicalBase (embed)
open StockSponsor.Live.Display (Context Tip Legal chosen readback replacement Preserved)

variable {k : Nat} {C D : Frame} {R : Root} {hk : 1 < k}

/-- No choice of a proof object for a terminal action is necessary. -/
def after (hk : 1 < k) (w : typed k (bracket C)) (a : Action k C)
    (h : Preserved a) : CutTree := by
  cases a
  case done t _ => exact embed t
  all_goals exact (replacement hk w _ h ()).erase

theorem after_eq (hk : 1 < k) (w : typed k (bracket C)) (a : Action k C)
    (h : Preserved a) (v : Tip a) :
    after hk w a h = (replacement hk w a h v).erase := by
  cases a
  case done => exact v.property.symm
  all_goals rfl

theorem injective (c : Context k C D) (x y : SourceTree k D) :
    (c.put x).erase = (c.put y).erase ↔ x.erase = y.erase := by
  induction c with
  | hole => exact Iff.rfl
  | wrap a f ih =>
    cases a <;> simp only [Context.put,Display.unary,Full.ITree.erase,CutTree.andT.injEq,
      CutTree.allT.injEq,CutTree.notT.injEq,CutTree.notF.injEq,CutTree.betaT.injEq,
      CutTree.betaF.injEq,CutTree.fresh.injEq,true_and,ih]
  | left a f t ih | right a t f ih =>
    cases a
    simp only [Context.put,Display.binary,Full.ITree.erase,CutTree.andF.injEq,true_and,and_true,ih]

def Ready (hk : 1 < k) (z : Event R k) :=
  typed k (bracket z.2.1) ∧ Legal (Eager.picture hk z.2.2)

def different (hk : 1 < k) (z : Event R k) (g : Ready hk z) :=
  let a := chosen hk z.2.2
  let h : Preserved a := Display.preserves hk g.1 (Eager.simulates hk z.2.2) g.2
  decide ((readback hk (Eager.picture hk z.2.2) g.2).erase ≠ after hk g.1 a h)

variable {p q : Page R k C} {t u : SourceTree k C} {z : Event R k}

theorem ready (a : Display.Exact hk p t z q u) : Ready hk z := by
  obtain ⟨_,w,h,_⟩ := a.cutout
  exact ⟨w,h⟩

theorem exact (a : Display.Exact hk p t z q u) :
    different hk z (ready a) = true ↔ t.erase ≠ u.erase := by
  obtain ⟨f,w,h,v,d,_,_,rfl,rfl⟩ := a.cutout
  rw [different,decide_eq_true_eq,after_eq _ _ _ _ v,ne_eq,ne_eq,injective]

#print axioms different
#print axioms exact
end StockSponsor.Live.Gentzen.Printed

set_option autoImplicit false
namespace StockSponsor.Live.Gentzen.Printed
open StockIndexedCutTree StockReadyAll RichGentzen
open StockTheoryLeafEnvelope (Root)
open StockSponsor.Live.Display (Context Tip Legal chosen readback replacement Preserved)
variable {k : Nat} {i : Input k} {C D : Frame} {R : Root}

theorem offset (c : Context k C D) (x y : SourceTree k D) :
    cuts (c.put x).erase + cuts y.erase = cuts (c.put y).erase + cuts x.erase := by
  induction c with
  | hole => exact Nat.add_comm ..
  | wrap a f ih =>
    cases a <;> simp only [Context.put,Display.unary,Full.ITree.erase,cuts,ih]
  | left a f t ih | right a t f ih =>
    specialize ih x y
    cases a <;> simp only [Context.put,Display.binary,Full.ITree.erase,cuts] <;> omega

def removed (hk : 1 < k) (z : Event R k) (g : Ready hk z) : Bool :=
  let a := chosen hk z.2.2
  let h : Preserved a := Display.preserves hk g.1 (Eager.simulates hk z.2.2) g.2
  decide (cuts (after hk g.1 a h) < cuts (readback hk (Eager.picture hk z.2.2) g.2).erase)

theorem detects {hk : 1 < k} {p q : Page R k C} {t u : SourceTree k C} {z : Event R k}
    (a : Display.Exact hk p t z q u) :
    removed hk z (ready a) = true ↔ cuts u.erase < cuts t.erase := by
  obtain ⟨f,w,h,v,d,_,_,rfl,rfl⟩ := a.cutout
  rw [removed,decide_eq_true_eq,after_eq _ _ _ _ v]
  have e := offset f (readback hk (Eager.picture hk z.2.2) h)
    (replacement hk w _ (Display.preserves hk w d.forget h) v)
  omega

theorem iff_drop {z : i.Command} (x : i.Board) (e : x.sheet.first = some z)
    (v : Ready i.high z) : removed i.high z v = true ↔ Drop i z := by
  constructor
  · intro b
    obtain ⟨_,_,a⟩ := situated x e
    exact ⟨_,_,_,_,a,(detects a).mp b⟩
  · rintro ⟨_,_,_,_,a,b⟩
    exact (detects a).mpr b

#print axioms offset
#print axioms detects
#print axioms iff_drop
end StockSponsor.Live.Gentzen.Printed

namespace StockSponsor.Live.Gentzen
open RichGentzen Signed
open RichGentzen.Internal (CutTree)
open StockLogicalBase (embed embed_check)
open Printed (cuts)
variable {k : Nat} {i : Input k}
namespace Input.Board

theorem outset (i : Input k) : (first i).view = (Eager.input i.high i.handle).erase :=
  Printed.painted (Display.launch_shows i.high i.handle)

theorem printed (x : i.Board) (h : x.sheet.first = none) :
    x.view = embed (x.print h).val := by
  obtain ⟨_,q⟩ := x.reached
  have a := (trace_unique q (run i.high i.handle).actual (x.sheet.closed.mp h)
    (run i.high i.handle).closed).2
  have b : x = (⟨(run i.high i.handle).result,_,(run i.high i.handle).actual⟩ : i.Board) := by
    cases x
    dsimp only at a
    cases a
    rfl
  rw [(x.print h).property,b]
  obtain ⟨t,v,d⟩ := i.tracked
  exact (Printed.painted v.reduction.last).trans d

end Input.Board


end StockSponsor.Live.Gentzen
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen
open RichGentzen.Internal (CutTree)

abbrev Edit := CutTree × CutTree

variable {k : Nat} {i : Input k}

namespace Input.Board

def locate (a : Address) (x : i.Board) : Option Edit :=
  match e : x.sheet.first with
  | none => none
  | some z =>
    let y := x.turn z e
    if z.1 = a then some (x.view,y.view) else locate a y
termination_by x
decreasing_by exact decreases i.high e

theorem located {p q : i.Sheet} {es : List i.Command} {z : i.Command}
    (v : Trace i.high p es q) (w : ∃ ls, Trace i.high (start i.handle) ls p)
    (b : ∃ ls, Trace i.high (start i.handle) ls q) (e : q.first = some z) :
    let a : i.Board := ⟨p,w⟩
    let x : i.Board := ⟨q,b⟩
    a.locate z.1 = some (x.view,(x.turn z e).view) := by
  dsimp only
  induction v with
  | nil p =>
    rw [locate]
    split
    · rename_i f; cases e.symm.trans f
    · rename_i t f
      cases Option.some.inj (e.symm.trans f)
      exact ite_eq_left rfl
  | @cons p q a u es h t ih =>
    have v := (Trace.cons h (t.append (Trace.one e))).single_use
    have ne : a ≠ z.1 := by
      intro c
      apply (List.nodup_cons.mp v).1
      rw [List.map_append]
      exact List.mem_append_right _ (List.mem_cons.mpr (.inl c))
    rw [locate]
    split
    · rename_i f; cases h.symm.trans f
    · rename_i z' f
      cases Option.some.inj (h.symm.trans f)
      rw [ite_eq_right ne]
      exact ih _ b e

end Input.Board

namespace Input

def atEdit (i : Input k) (z : i.Command) := (Board.first i).locate z.1

theorem recorded (x : i.Board) {z : i.Command} (e : x.sheet.first = some z) :
    i.atEdit z = some (x.view,(x.turn z e).view) := by
  obtain ⟨_,h⟩ := x.reached
  exact Board.located h (Board.first i).reached x.reached e

theorem exactEdit {x : i.Board} {z : i.Command} {t u}
    (v : Display.Exact i.high x.sheet t z (revise i.high x.sheet z.1) u) :
    i.atEdit z = some (t.erase,u.erase) := by
  rw [recorded x v.selected, Board.view, Board.view, Printed.painted v.before]
  exact congrArg (fun a => some (t.erase,a)) (Printed.painted v.after)

theorem drops (x : i.Board) {z : i.Command} (e : x.sheet.first = some z) :
    Printed.cuts (x.turn z e).view < Printed.cuts x.view ↔ Printed.Drop i z := by
  obtain ⟨t,u,h⟩ := Printed.situated x e
  obtain ⟨a,b⟩ := Prod.mk.inj (Option.some.inj ((recorded x e).symm.trans (exactEdit (x:=x) h)))
  rw [a,b, ← Printed.detects h]
  exact Printed.iff_drop x e _

#print axioms Board.located
#print axioms exactEdit
#print axioms drops
end Input
end StockSponsor.Live.Gentzen
