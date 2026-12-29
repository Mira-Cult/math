import OperationalController.Physical.AutoPlaced
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen
open WOEditor.Direct (Source)
open WOEditor.Direct.Terminal (asks picture)
open Aperture.Descent (Stream)
open StockReadyAll (SourceTree)
variable {k : Nat} {i : Input k} {s : Source k} {o : Stream}
  {a b : Mark (k-2)} {z : Option (Nat × Nat)}

namespace Printed
theorem changes {z : i.Command} (x : i.Board) (e : x.sheet.first = some z)
    (v : Ready i.high z) : different i.high z v = true ↔ Alters i z := by
  constructor
  · intro b
    obtain ⟨_,_,a⟩ := situated x e
    exact ⟨_,_,_,_,a,(exact a).mp b⟩
  · rintro ⟨_,_,_,_,a,b⟩
    exact (exact a).mpr b

end Printed
end StockSponsor.Live.Gentzen
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen.Bare.Discharge
open Z3Source
open StockIndexedSourceScopedRoute (lookupScope)
open Shift (reserve)
open Aperture.Bridge (graph)
open Aperture.Names (numeral)
open WOEditor (entry)
open RichGentzen Signed
open RichGentzen.Internal (CutTree)
open Printed (cuts press)
open StockLogicalBase (embed)
variable {k j x : Nat} {i : Input k} {p : Pf} {a : Fm} {t : CutTree} {C : Br}
variable (f : Assignment i) {w : List Nat} {y : Move k}

variable {d : Input k} {v : Window d} {B : Type}

def changes (y : Move k) :=
  Printed.different y.job.high y.op (by
    obtain ⟨_,_,h⟩ := Printed.situated y.board y.next
    exact Printed.ready h)

theorem changes_iff (y : Move k) :
    (changes y = true ↔ before y ≠ after y) ∧
    (changes y = true ↔ y.src ≠ y.dst) ∧
    (changes y = true ↔ Printed.Alters y.job y.op) := by
  obtain ⟨t,u,b⟩ := y.selected
  have h : changes y = true ↔ y.src ≠ y.dst :=
    (Printed.exact b.1).trans (not_congr b.2.2.2.2.2.1).symm
  exact ⟨h.trans (not_congr (Zipper.faithful _)),h,Printed.changes y.board y.next _⟩

#print axioms changes_iff
end StockSponsor.Live.Gentzen.Bare.Discharge
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen.Frontier
open RichGentzen RichGentzen.Signed StockIndexedCutTree
open StockTheoryLeafEnvelope (Root nominal)
open StockLazyShellLocal (Handle)
open StockLazyUnifiedFront
open StockLazyUnifiedCommand (Instr)
open RichGentzen.Internal (CutTree)
open StockReadyAll (SourceTree)
open Z3Source (Pf Fm Ctx infer)
open StockIndexedSourceScopedRoute (lookupExact lookupScope scopedChild)
variable {k j : Nat} {hk : 1 < k} {R : Root} {F D V : Frame}
    {u : Handle R k F} {i : Input k}
variable {p q : Pf} {t z : CutTree} {a b : Z3Source.Site} {x : Nat}
    {C H : Ctx} {A : Fm} {α : E}
variable {L M : Zipper} {l₀ l₁ : List Bool} {r : Bool}
namespace FixedSite
open Display (Context physical)
variable {e : Outer} {v y : CutTree} {j₀ : i.Command} {d : i.Board}
variable {w : Address} {l : List Nat}

def surround (l : Link k F D) (L : Zipper) : Zipper :=
  match l with
  | .pass => L
  | .andT a b .. => Outer.andT a b :: L
  | .fresh s a n .. => Outer.fresh s a n :: L
  | .betaT s a x .. => Outer.betaT s a x :: L
  | .betaF s a x .. => Outer.betaF s a x :: L
  | .notT a .. => Outer.notT a :: L
  | .notF a .. => Outer.notF a :: L
  | .allT s a x .. => Outer.allT s a x :: L

def expose : {F D : Frame} → Context k F D → Zipper
  | _,_,.hole => []
  | _,_,.wrap l g => surround l (expose g)
  | _,_,.left (.andF a b ..) g t => .left a b t.erase :: expose g
  | _,_,.right (.andF a b ..) t g => .right a b t.erase :: expose g

def free : Outer → Bool
  | .cutL .. | .cutR .. | .thin .. => false
  | _ => true

def Open : Zipper → Prop
  | [] => True
  | e::l => free e = true ∧ Open l

theorem isOpen (g : Context k F D) : Open (expose g) := by
  induction g with
  | hole => trivial
  | wrap e _ ih => cases e <;> first | exact ih | exact ⟨rfl,ih⟩
  | left e _ _ ih | right e _ _ ih => cases e; exact ⟨rfl,ih⟩

theorem projected (g : Context k F D) (p : SourceTree k D) :
    (g.put p).erase = Zipper.put (expose g) p.erase := by
  induction g with
  | hole => rfl
  | wrap e _ ih =>
    cases e <;> simp only [Context.put,Display.unary,Full.ITree.erase,ih] <;> rfl
  | left e _ _ ih | right e _ _ ih =>
    cases e
    simp only [Context.put,Display.binary,Full.ITree.erase,ih]
    rfl

theorem addressed (g : Context k F D) : Zipper.path (expose g) = g.path.map Bool.toNat := by
  induction g with
  | hole => rfl
  | wrap e _ ih =>
    cases e <;> first | exact ih | exact congrArg (List.cons 0) ih
  | left e _ _ ih => cases e; exact congrArg (List.cons 0) ih
  | right e _ _ ih => cases e; exact congrArg (List.cons 1) ih

structure AtCommand (d : i.Board) (j : i.Command) (h : d.sheet.first = some j)
    (w : Address) (L : Zipper) (v y : CutTree) : Prop where
  actual : physical d.sheet j.1 = some w
  path : Zipper.path L = w.map Bool.toNat
  legal : Open L
  before : d.view = Zipper.put L v
  after : (d.turn j h).view = Zipper.put L y

theorem atCommand (d : i.Board) (h : d.sheet.first = some j₀) :
    ∃ w L v y, AtCommand d j₀ h w L v y := by
  obtain ⟨p,q,e⟩ := Printed.situated d h
  obtain ⟨a,b⟩ := Prod.mk.inj (Option.some.inj
    ((Input.recorded d h).symm.trans (Input.exactEdit (x:=d) e)))
  obtain ⟨g,_,_,_,_,_,_,c,_,r,s,_⟩ := e.position
  rw [r] at a
  rw [s] at b
  exact ⟨_,_,_,_,c,addressed g,isOpen g,a.trans (projected ..),b.trans (projected ..)⟩

#print axioms isOpen
#print axioms projected
#print axioms addressed
#print axioms atCommand
end FixedSite
end StockSponsor.Live.Gentzen.Frontier
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen.Frontier
open RichGentzen RichGentzen.Signed StockIndexedCutTree
open StockTheoryLeafEnvelope (Root nominal)
open StockLazyShellLocal (Handle)
open StockLazyUnifiedFront
open StockLazyUnifiedCommand (Instr)
open RichGentzen.Internal (CutTree)
open StockReadyAll (SourceTree)
open Z3Source (Pf Fm Ctx infer)
open StockIndexedSourceScopedRoute (lookupExact lookupScope scopedChild)
variable {k j : Nat} {hk : 1 < k} {R : Root} {F D V : Frame}
    {u : Handle R k F} {i : Input k}
variable {p q : Pf} {t z : CutTree} {a b : Z3Source.Site} {x : Nat}
    {C H : Ctx} {A : Fm} {α : E}
variable {L M : Zipper} {l₀ l₁ : List Bool} {r : Bool}
namespace FixedSite
open Display (Context physical)
variable {e : Outer} {v y : CutTree} {j₀ : i.Command} {d : i.Board}
variable {w : Address} {l : List Nat}

def branch (t : CutTree) (x : Nat) := (Outer.split t x).map Prod.snd

def atSub (t : CutTree) : List Nat → Option CutTree
  | [] => some t
  | x::a => (branch t x).bind (fun z => atSub z a)

def Barrier : CutTree → Prop
  | .cut .. | .thin .. => True
  | _ => False

theorem noBarrier (g : free e) (t : CutTree) : ¬ Barrier (e.put t) := by
  cases e <;> first | exact (Bool.false_ne_true g).elim | exact id

theorem own (e : Outer) (t : CutTree) : branch (e.put t) e.side = some t := by
  rw [branch,Outer.get]
  rfl

theorem off (t z : CutTree) (d : e.side ≠ x) :
    branch (e.put t) x = branch (e.put z) x := by
  cases e <;> rcases x with _|_|x <;> first | rfl | exact (d rfl).elim

theorem projectedSub (t : CutTree) (l : List Nat) :
    (Zipper.atPath t l).map Prod.snd = atSub t l := by
  induction l generalizing t with
  | nil => rfl
  | cons x l ih =>
    rw [atSub,branch,Zipper.atPath]
    cases Outer.split t x with
    | none => rfl
    | some q =>
      rcases q with ⟨_,u⟩
      change _ = atSub u l
      rw [←ih]
      simp only [bind,Option.bind_some]
      cases Zipper.atPath u l <;> rfl

theorem below (L : Zipper) (t : CutTree) (l : List Nat) :
    atSub (Zipper.put L t) (Zipper.path L ++ l) = atSub t l := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    change atSub (e.put _) (e.side::(Zipper.path L ++ l)) = _
    rw [atSub,own,Option.bind_some]
    exact ih

theorem here (L : Zipper) (t : CutTree) :
    atSub (Zipper.put L t) (Zipper.path L) = some t := by
  rw [←projectedSub,Zipper.get]
  rfl

theorem frozen (g : Open L) (h : atSub (Zipper.put L t) l = some v)
    (b : Barrier v) (d : ¬ Zipper.path L <+: l) (z : CutTree) :
    atSub (Zipper.put L z) l = some v := by
  induction L generalizing l with
  | nil => exact (d List.nil_prefix).elim
  | cons e L ih =>
    cases l with
    | nil =>
      change some (e.put _) = some v at h
      cases h
      exact (noBarrier g.1 _ b).elim
    | cons x l =>
      change atSub (e.put _) (x::l) = _ at h ⊢
      rw [atSub] at h ⊢
      by_cases c : e.side = x
      · subst x
        rw [own,Option.bind_some] at h ⊢
        exact ih g.2 h (fun u => d (List.cons_prefix_cons.mpr ⟨rfl,u⟩))
      rw [off _ (List.foldr Outer.put t L) c]
      exact h

theorem neverBelow (g : Open L) (h : atSub (Zipper.put L t) l = some v)
    (b : Barrier v) (d : l <+: Zipper.path L) : l = Zipper.path L := by
  induction L generalizing l with
  | nil => exact List.prefix_nil.mp d
  | cons e L ih =>
    cases l with
    | nil =>
      change some (e.put _) = some v at h
      cases h
      exact (noBarrier g.1 _ b).elim
    | cons x l =>
      obtain ⟨rfl,u⟩ := List.cons_prefix_cons.mp d
      change atSub (e.put _) (e.side::l) = _ at h
      rw [atSub,own,Option.bind_some] at h
      exact congrArg (List.cons _) (ih g.2 h u)

#print axioms noBarrier
#print axioms off
#print axioms projectedSub
#print axioms below
#print axioms here
#print axioms frozen
#print axioms neverBelow
end FixedSite
end StockSponsor.Live.Gentzen.Frontier
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen.Frontier
open RichGentzen RichGentzen.Signed StockIndexedCutTree
open StockTheoryLeafEnvelope (Root nominal)
open StockLazyShellLocal (Handle)
open StockLazyUnifiedFront
open StockLazyUnifiedCommand (Instr)
open RichGentzen.Internal (CutTree)
open StockReadyAll (SourceTree)
open Z3Source (Pf Fm Ctx infer)
open StockIndexedSourceScopedRoute (lookupExact lookupScope scopedChild)
variable {k j : Nat} {hk : 1 < k} {R : Root} {F D V : Frame}
    {u : Handle R k F} {i : Input k}
variable {p q : Pf} {t z : CutTree} {a b : Z3Source.Site} {x : Nat}
    {C H : Ctx} {A : Fm} {α : E}
variable {L M : Zipper} {l₀ l₁ : List Bool} {r : Bool}
namespace FixedSite
open Bare (Plan Strategy Move)
open Bare.Discharge (before changes changes_iff)
open Bare.Discharge renaming after → nextView
open StockLogicalBase (embed)
open Printed (cuts)
variable {u₀ v y : CutTree} {g : Assignment i}
variable {w : List Nat} {l s : List (Move k)} {Y : Move k}
variable {j₀ : i.Command} {d : i.Board} {q₀ : Address} {l₀' : List Nat}

def pivot : CutTree → Option E
  | .cut a .. => some a
  | _ => none

def seen (w : List Nat) (α : E) (t : CutTree) :=
  decide ((atSub t w).bind pivot = some α)

end FixedSite
end StockSponsor.Live.Gentzen.Frontier
