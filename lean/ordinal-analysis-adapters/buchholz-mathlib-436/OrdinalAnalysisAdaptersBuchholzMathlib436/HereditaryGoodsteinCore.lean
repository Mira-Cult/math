import Mathlib.SetTheory.Ordinal.Veblen
import Mathlib.SetTheory.Ordinal.Notation
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option maxHeartbeats 300000
universe u v
namespace OrdinalAnalysis.HereditaryGoodstein
open Ordinal
open scoped Ordinal
/-- Hereditary decreasing exponent words with opaque coefficients in X. -/
inductive Tree (X : Type u)
  | nil
  | cons (exponent : Tree X) (coefficient : X) (tail : Tree X)
  deriving Repr

inductive Before {X : Type u} (r : X→X→Prop) : Tree X→Tree X→Prop
  | nil (a : Tree X) (x : X) (t : Tree X) : Before r .nil (.cons a x t)
  | exp {a b : Tree X} {x y : X} {s t : Tree X} : Before r a b → Before r (.cons a x s) (.cons b y t)
  | coeff {a : Tree X} {x y : X} {s t : Tree X} : r x y → Before r (.cons a x s) (.cons a y t)
  | tail {a : Tree X} {x : X} {s t : Tree X} : Before r s t → Before r (.cons a x s) (.cons a x t)
def HeadBelow {X : Type u} (r : X→X→Prop) (a : Tree X) : Tree X→Prop
  | .nil=>True | .cons b _ _=>Before r b a
inductive Legal {X : Type u} (r : X→X→Prop) : Tree X→Prop
  | nil : Legal r .nil
  | cons {a t : Tree X} {x : X} : Legal r a→Legal r t→HeadBelow r a t→Legal r (.cons a x t)

def support {X : Type u} : Tree X→List X
  | .nil=>[]
  | .cons a x t=>support a ++ x::support t

abbrev G {X : Type u} (r : X→X→Prop) := {t : Tree X // Legal r t}
def wrap {X : Type u} (c : X) (t : Tree X) : Tree X := .cons t c .nil
def powers {X : Type u} (c : X) (n : Nat) (t : Tree X) : Tree X :=
  n.rec t (fun _ z=>wrap c z)
def q {X : Type u} (c : X) (n : Nat) : Tree X := powers c n .nil

theorem wrapLegal {X : Type u} {r : X→X→Prop} (c : X) {t : Tree X} (h : Legal r t) : Legal r (wrap c t) :=
  .cons h .nil trivial
theorem powersLegal {X : Type u} {r : X→X→Prop} (c : X) (n : Nat) {t : Tree X} (h : Legal r t) : Legal r (powers c n t) := by
  induction n with
  | zero=>exact h
  | succ n ih=>exact wrapLegal c ih
theorem qLegal {X : Type u} {r : X→X→Prop} (c : X) (n : Nat) : Legal r (q c n) := powersLegal c n .nil

theorem powerMono {X : Type u} {r : X→X→Prop} (c : X) (n : Nat) {a b : Tree X} (h : Before r a b) :
    Before r (powers c n a) (powers c n b) := by
  induction n with
  | zero=>exact h
  | succ n ih=>exact .exp ih
theorem qLt {X : Type u} {r : X→X→Prop} (c : X) {i j : Nat} (h : i<j) : Before r (q c i) (q c j) := by
  induction j generalizing i with
  | zero=>omega
  | succ j ih=>cases i with
    | zero=>exact .nil _ _ _
    | succ i=>exact .exp (ih (by omega))
theorem nilLe {X : Type u} {r : X→X→Prop} (t : Tree X) : t=.nil ∨ Before r .nil t := by
  cases t with
  | nil=>exact .inl rfl
  | cons a x t=>exact .inr (.nil _ _ _)
theorem qBeforePower {X : Type u} {r : X→X→Prop} (c : X) {i n : Nat} (h : i<n) (t : Tree X) :
    Before r (q c i) (powers c n t) := by
  induction n generalizing i with
  | zero=>omega
  | succ n ih=>cases i with
    | zero=>exact .nil _ _ _
    | succ i=>exact .exp (ih (by omega))

theorem powersSupport {X : Type u} (c x : X) (n : Nat) (t : Tree X) :
    x∈support (powers c n t) ↔ x∈support t ∨ 0<n ∧ x=c := by
  induction n with
  | zero=>simp [powers]
  | succ n ih=>
    change x∈support (wrap c (powers c n t)) ↔ _
    simp [wrap,support,ih]
    tauto
theorem qSupport {X : Type u} (c x : X) (n : Nat) (hn : 0<n) :
    x∈support (q c n) ↔ x=c := by simp [q,powersSupport,hn,support]

def nodes {X : Type u} : Tree X→Nat
  | .nil=>1 | .cons a _ t=>nodes a+nodes t+1

theorem Before.total {X : Type u} {r : X→X→Prop}
    (hr : ∀ x y,x=y ∨ r x y ∨ r y x) (a b : Tree X) :
    a=b ∨ Before r a b ∨ Before r b a := by
  have H : ∀ k (a b : Tree X),nodes a+nodes b≤k→a=b ∨ Before r a b ∨ Before r b a := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih=>
      intro a b h
      cases a with
      | nil=>cases b with
        | nil=>exact .inl rfl
        | cons b y t=>exact .inr (.inl (.nil _ _ _))
      | cons a x s=>cases b with
        | nil=>exact .inr (.inr (.nil _ _ _))
        | cons b y t=>
          simp only [nodes] at h
          rcases ih (nodes a+nodes b) (by omega) a b le_rfl with e|e|e
          · subst b
            rcases hr x y with e|e|e
            · subst y
              rcases ih (nodes s+nodes t) (by omega) s t le_rfl with e|e|e
              · subst t;exact .inl rfl
              · exact .inr (.inl (.tail e))
              · exact .inr (.inr (.tail e))
            · exact .inr (.inl (.coeff e))
            · exact .inr (.inr (.coeff e))
          · exact .inr (.inl (.exp e))
          · exact .inr (.inr (.exp e))
  exact H _ _ _ le_rfl

def map {X : Type u} {Y : Type v} (f : X→Y) : Tree X→Tree Y
  | .nil=>.nil
  | .cons a x t=>.cons (map f a) (f x) (map f t)
theorem mapSupport {X : Type u} {Y : Type v} (f : X→Y) (t : Tree X) :
    support (map f t)=(support t).map f := by
  induction t with
  | nil=>rfl
  | cons a x t ha ht=>simp [map,support,ha,ht]
theorem Before.map {X : Type u} {Y : Type v} {r : X→X→Prop} {s : Y→Y→Prop}
    (f : X→Y) (hf : ∀ x y,r x y→s (f x) (f y)) {a b : Tree X} (h : Before r a b) :
    Before s (map f a) (map f b) := by
  induction h with
  | nil=>exact .nil _ _ _
  | exp _ ih=>exact .exp ih
  | coeff h=>exact .coeff (hf _ _ h)
  | tail _ ih=>exact .tail ih

theorem Legal.map {X : Type u} {Y : Type v} {r : X→X→Prop} {s : Y→Y→Prop}
    (f : X→Y) (hf : ∀ x y,r x y→s (f x) (f y)) {t : Tree X} (h : Legal r t) : Legal s (map f t) := by
  induction h with
  | nil=>exact .nil
  | @cons a t x ha ht hb ihA ihT=>
    apply Legal.cons ihA ihT
    cases t with
    | nil=>trivial
    | cons b y z=>exact Before.map f hf hb

def toNote : Tree Nat→ONote
  | .nil=>0
  | .cons a x t=>ONote.oadd (toNote a) (Nat.succPNat x) (toNote t)

theorem noteCmpLt {a b : Tree Nat} (h : Before (·<·) a b) :
    ONote.cmp (toNote a) (toNote b)=.lt := by
  induction h with
  | nil=>rfl
  | exp _ ih=>simp [toNote,ONote.cmp,ih,Ordering.then]
  | @coeff a x y s t h=>
    have he : ONote.cmp (toNote a) (toNote a)=.eq := by
      induction a with
      | nil=>rfl
      | cons e n s ihE ihS=>simp [toNote,ONote.cmp,ihE,ihS,Ordering.then,_root_.cmp,cmpUsing]
    have hc : cmp (x+1) (y+1)=.lt:=by simp [_root_.cmp,cmpUsing,show x+1<y+1 by omega]
    simp [toNote,ONote.cmp,he,Ordering.then,hc]
  | @tail a x s t h ih=>
    have he : ONote.cmp (toNote a) (toNote a)=.eq := by
      induction a with
      | nil=>rfl
      | cons e n s ihE ihS=>simp [toNote,ONote.cmp,ihE,ihS,Ordering.then,_root_.cmp,cmpUsing]
    simp [toNote,ONote.cmp,he,Ordering.then,ih,_root_.cmp,cmpUsing]

theorem toNoteNF {t : Tree Nat} (h : Legal (·<·) t) : ONote.NF (toNote t) := by
  induction h with
  | nil=>exact ONote.NF.zero
  | @cons a t x ha ht hb ihA ihT =>
    apply ONote.NF.oadd ihA
    cases t with
    | nil=>exact ONote.NFBelow.zero
    | cons b y u =>
      have hc : ONote.cmp (toNote b) (toNote a)=.lt := noteCmpLt hb
      letI := ihA
      letI : ONote.NF (toNote b):=ihT.fst
      have ht := ONote.cmp_compares (toNote b) (toNote a)
      rw [hc] at ht
      exact ONote.NFBelow.oadd ihT.fst ihT.snd' ht

theorem noteBefore {a b : Tree Nat} (ha : Legal (·<·) a) (hb : Legal (·<·) b) (h : Before (·<·) a b) :
    (toNote a).repr<(toNote b).repr := by
  letI:=toNoteNF ha
  letI:=toNoteNF hb
  have hc := ONote.cmp_compares (toNote a) (toNote b)
  rw [noteCmpLt h] at hc
  exact hc

theorem noteCompare {a b : Tree Nat} (ha : Legal (·<·) a) (hb : Legal (·<·) b) :
    Before (·<·) a b ↔ (toNote a).repr<(toNote b).repr := by
  constructor
  · exact noteBefore ha hb
  · intro h
    rcases Before.total (r:=fun x y : Nat=>x<y) (fun x y=>by omega) a b with e|e|e
    · subst b;exact (lt_irrefl _ h).elim
    · exact e
    · exact ((noteBefore hb ha e).not_ge h.le).elim

#print axioms noteCompare
#print axioms qLt
#print axioms qBeforePower
#print axioms powersSupport
end OrdinalAnalysis.HereditaryGoodstein
