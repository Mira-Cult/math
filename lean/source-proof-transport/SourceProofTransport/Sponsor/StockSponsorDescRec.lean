import SourceProofTransport.Sponsor.StockSponsorDescriptor
/-!
**Search terms** · primitive recursion over relation descriptors |
typed traversal | first and second endpoints | diagram rows
-/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.Static
open Aperture.Bridge (PR test)
open Aperture.Batch (encode decode decoded)
open Aperture.Code (unary one two left right pair inc pred constant consCode hd tl
  chooseZero eqIf ltIf add sub)
open StockIndexedUnifiedPRScaffold (vec nodeCode)

variable {X Y Z A B C : Type} {u v w : X → Nat} {r : X → Nat → Nat → Prop}

open RichGentzen RichGentzen.Signed
open Z3Source (SortTy NumTm Tm Fm Pf Seq)
open StockIndexedUnifiedPRPaint (termWord)
open StockIndexedUnifiedFiniteWords (signWord)
open StockIndexedUnifiedPRArithmetic (inspectWord inspectVec inspectNode)
open StockIndexedSourcePRScope (packVec)

open StockPALeavesSymbolicThree (impF impT rightF leftT numberFrom)
open StockPALeavesSymbolicSix (rightT)
open StockSealedRelationTermSelf (Desc NatTerm Mode Request Sketch NumSupport NatView)
open StockScopedLinkedNumber (Basis Layout prepareNumber)
open Numerals (Term)

open Relate

namespace DRec

variable {J B : Type} [Pack J] [Pack B] {f : D → J → B}

theorem shape (a : D) : code a = descr a := rfl

def result (f : D → J → B) (q : D × J) := f q.1 q.2
def rank (q : D × J) := code q.1
def rel (f : D → J → B) := Below (code : D × J → Nat) rank (fun x => code (result f x))

abbrev Sub (f : D → J → B) (u : X → Nat) (r : X → Nat → Nat → Prop) (a : X → D) :=
  ∀ {j : X → J}, Rep u j → Task u r (fun x => f (a x) (j x))

def subcall {a b : X → D} {j : X → J} (_ : Rep u j) (p : Rep u a)
    (smaller : ∀ x, code (a x) < code (b x)) : Sub f u (fun x => rel f (b x,j x)) a :=
  fun {k} l => Task.call (p.pair l) _ (fun x => ⟨(a x,k x),smaller x,rfl,rfl⟩)

structure Rules (f : D → J → B) where
  readCase : ∀ {X : Type} {u : X → Nat} {r : X → Nat → Nat → Prop} {j : X → J} {a : X → E} {b : X → E},
    Rep u j → Rep u a → Rep u b →
    Task u r (fun x => f (D.read (a x) (b x)) (j x))
  selfCase : ∀ {X : Type} {u : X → Nat} {r : X → Nat → Nat → Prop} {j : X → J} {a : X → E},
    Rep u j → Rep u a →
    Task u r (fun x => f (D.self (a x)) (j x))
  termCase : ∀ {X : Type} {u : X → Nat} {r : X → Nat → Nat → Prop} {j : X → J} {a : X → Term},
    Rep u j → Rep u a →
    Task u r (fun x => f (D.term (a x)) (j x))
  linkCase : ∀ {X : Type} {u : X → Nat} {r : X → Nat → Nat → Prop} {j : X → J} {a : X → E} {b : X → E} {c : X → Bool},
    Rep u j → Rep u a → Rep u b → Rep u c →
    Task u r (fun x => f (D.link (a x) (b x) (c x)) (j x))
  diagCase : ∀ {X : Type} {u : X → Nat} {r : X → Nat → Nat → Prop} {j : X → J} {a : X → E} {b : X → E},
    Rep u j → Rep u a → Rep u b →
    Task u r (fun x => f (D.diag (a x) (b x)) (j x))
  flipCase : ∀ {X : Type} {u : X → Nat} {r : X → Nat → Nat → Prop} {j : X → J} {a : X → D},
    Rep u j → Rep u a → Sub f u r a →
    Task u r (fun x => f (D.flip (a x)) (j x))
  chainCase : ∀ {X : Type} {u : X → Nat} {r : X → Nat → Nat → Prop} {j : X → J} {a : X → D} {b : X → D},
    Rep u j → Rep u a → Rep u b → Sub f u r a → Sub f u r b →
    Task u r (fun x => f (D.chain (a x) (b x)) (j x))

def readCase (op : Rules f) :
    let q := fun x : E × E × J => (D.read x.1 x.2.1,x.2.2)
    Task (fun x => code (q x)) (fun x => rel f (q x)) (fun x => result f (q x)) := by
  intro q
  let z := Rep.ofInput q
  have a := Rep.extract z.first.out 1 (fun x => x.1)
    (by intro x; simp [q,shape,descr,inspectNode] <;> rfl)
  have b := Rep.extract z.first.out 2 (fun x => x.2.1)
    (by intro x; simp [q,shape,descr,inspectNode] <;> rfl)
  exact op.readCase z.second a b

def selfCase (op : Rules f) :
    let q := fun x : E × J => (D.self x.1,x.2)
    Task (fun x => code (q x)) (fun x => rel f (q x)) (fun x => result f (q x)) := by
  intro q
  let z := Rep.ofInput q
  have a := Rep.extract z.first.out 1 (fun x => x.1)
    (by intro x; simp [q,shape,descr,inspectNode] <;> rfl)
  exact op.selfCase z.second a

def termCase (op : Rules f) :
    let q := fun x : Term × J => (D.term x.1,x.2)
    Task (fun x => code (q x)) (fun x => rel f (q x)) (fun x => result f (q x)) := by
  intro q
  let z := Rep.ofInput q
  have a := Rep.extract z.first.out 1 (fun x => x.1)
    (by intro x; simp [q,shape,descr,inspectNode] <;> rfl)
  exact op.termCase z.second a

def linkCase (op : Rules f) :
    let q := fun x : E × E × Bool × J => (D.link x.1 x.2.1 x.2.2.1,x.2.2.2)
    Task (fun x => code (q x)) (fun x => rel f (q x)) (fun x => result f (q x)) := by
  intro q
  let z := Rep.ofInput q
  have a := Rep.extract z.first.out 1 (fun x => x.1)
    (by intro x; simp [q,shape,descr,inspectNode] <;> rfl)
  have b := Rep.extract z.first.out 2 (fun x => x.2.1)
    (by intro x; simp [q,shape,descr,inspectNode] <;> rfl)
  have c := Rep.extract z.first.out 3 (fun x => x.2.2.1)
    (by intro x; simp [q,shape,descr,inspectNode] <;> rfl)
  exact op.linkCase z.second a b c

def diagCase (op : Rules f) :
    let q := fun x : E × E × J => (D.diag x.1 x.2.1,x.2.2)
    Task (fun x => code (q x)) (fun x => rel f (q x)) (fun x => result f (q x)) := by
  intro q
  let z := Rep.ofInput q
  have a := Rep.extract z.first.out 1 (fun x => x.1)
    (by intro x; simp [q,shape,descr,inspectNode] <;> rfl)
  have b := Rep.extract z.first.out 2 (fun x => x.2.1)
    (by intro x; simp [q,shape,descr,inspectNode] <;> rfl)
  exact op.diagCase z.second a b

def flipCase (op : Rules f) :
    let q := fun x : D × J => (D.flip x.1,x.2)
    Task (fun x => code (q x)) (fun x => rel f (q x)) (fun x => result f (q x)) := by
  intro q
  let z := Rep.ofInput q
  have a := Rep.extract z.first.out 1 (fun x => x.1)
    (by intro x; simp [q,shape,descr,inspectNode] <;> rfl)
  refine op.flipCase z.second a ?_
  · refine subcall z.second a ?_
    intro x
    rw [shape,shape,descr]
    apply word_child
    simp

def chainCase (op : Rules f) :
    let q := fun x : D × D × J => (D.chain x.1 x.2.1,x.2.2)
    Task (fun x => code (q x)) (fun x => rel f (q x)) (fun x => result f (q x)) := by
  intro q
  let z := Rep.ofInput q
  have a := Rep.extract z.first.out 1 (fun x => x.1)
    (by intro x; simp [q,shape,descr,inspectNode] <;> rfl)
  have b := Rep.extract z.first.out 2 (fun x => x.2.1)
    (by intro x; simp [q,shape,descr,inspectNode] <;> rfl)
  refine op.chainCase z.second a b ?_ ?_
  · refine subcall z.second a ?_
    intro x
    rw [shape,shape,descr]
    apply word_child
    simp
  · refine subcall z.second b ?_
    intro x
    rw [shape,shape,descr]
    apply word_child
    simp

local macro "readKind" : tactic =>
  `(tactic| simp only [readTag,clock_code,pair_code,shape,descr,nodeCode])

def run (op : Rules f) : Rep code (result f) := by
  let choices := [(readCase op).box,(selfCase op).box,(termCase op).box,(linkCase op).box,(diagCase op).box,(flipCase op).box,(chainCase op).box]
  refine combine rank (result f) (Rep.ofInput (id : D × J → D × J)).first.out
    (branch (dispatch (readTag (left (.proj 0))) choices) ?_)
  rintro ⟨a,j⟩
  cases a
  case read a b =>
    exact dispatch_hit (i:=0) (by readKind) rfl ((readCase op).holds (a,b,j))
  case self a =>
    exact dispatch_hit (i:=1) (by readKind) rfl ((selfCase op).holds (a,j))
  case term a =>
    exact dispatch_hit (i:=2) (by readKind) rfl ((termCase op).holds (a,j))
  case link a b c =>
    exact dispatch_hit (i:=3) (by readKind) rfl ((linkCase op).holds (a,b,c,j))
  case diag a b =>
    exact dispatch_hit (i:=4) (by readKind) rfl ((diagCase op).holds (a,b,j))
  case flip a =>
    exact dispatch_hit (i:=5) (by readKind) rfl ((flipCase op).holds (a,j))
  case chain a b =>
    exact dispatch_hit (i:=6) (by readKind) rfl ((chainCase op).holds (a,b,j))

def applyAt (op : Rules f) {a : X → D} {j : X → J} (t : Rep u a) (h : Rep u j) :
    Rep u (fun x => f (a x) (j x)) := Rep.ofCode (result f) (run op) (t.pair h)

#print axioms run
end DRec

def endRules : DRec.Rules (fun d (_ : Nat) => d.ends) where
  readCase _ x y := (x.pair y).finish
  selfCase _ x := (x.pair x).finish
  termCase _ x := (x.Term_value.pair x.Term_value).finish
  linkCase _ x y _ := (x.pair y).finish
  diagCase _ x y := (x.pair y).finish
  flipCase j _ recd := (recd j).endWith fun _ p => p.second.pair p.first
  chainCase j _ _ l r := (l j).thenBoth (r j) fun _ p q => p.first.pair q.second

def Rep.D_ends {d : X → D} (p : Rep u d) : Rep u (fun x => (d x).ends) :=
  DRec.applyAt endRules p (Rep.K 0)

#print axioms Rep.D_ends
end StockSponsor.Static
