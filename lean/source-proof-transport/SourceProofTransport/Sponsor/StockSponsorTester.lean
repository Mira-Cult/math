import SourceProofTransport.Sponsor.StockSponsorPlug

/-!
**Search terms** · linked Number tester | arithmetical closure reification |
additive shift | multiplicative scale | finite argument transformer |
inherited callback | original arithmetic variables

A digit retains its full source support and target value. A multiplication
step temporarily gives the saved left term a new shifted tester with
an empty base action, distinct from the ordinary additive tester.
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

open StockPALeavesSymbolicThree (impF impT rightF leftT testBody stepBody invMatrix)
open StockPALeavesSymbolicSix (rightT base shift scale fromOldNumber Tester Finish Program)
open StockPALeavesSymbolicSix renaming close → finishTest

namespace Numerals


inductive Term where
  | old (x y : E) (d : Line)
  | zero
  | succ (a : Term)
  | add (a b : Term)
  | mul (a b : Term)

def Term.value : Term → E
  | .old _ y _ => y
  | .zero => .zero
  | .succ a => .succ a.value
  | .add a b => .add a.value b.value
  | .mul a b => .mul a.value b.value

def Term.program : Term → Program
  | .old x y d =>
    if x = y then fromOldNumber x
    else fun p C f => fromOldNumber x p C (fun D => p.move x y d D f)
  | .zero => fun p => p.start
  | .succ a => fun p C f => a.program p C (fun D => p.step a.value D f)
  | .add a b => fun p => b.program (shift p a.value (a.program p))
  | .mul a b => fun p => b.program (scale p a.value a.program)

def word : Term → Nat
  | .old x y d => nodeCode 0 [code y,code x,code d]
  | .zero => nodeCode 1 [code E.zero]
  | .succ a => nodeCode 2 [code (E.succ a.value),word a]
  | .add a b => nodeCode 3 [code (E.add a.value b.value),word a,word b]
  | .mul a b => nodeCode 4 [code (E.mul a.value b.value),word a,word b]

instance : Pack Term := ⟨word⟩
theorem term_code (t : Term) : code t = word t := rfl

inductive Gauge where
  | ground (Q : E)
  | plus (a : Term) (p : Gauge)
  | times (a : Term) (p : Gauge)
  | carry (c : E) (p : Gauge)

abbrev Action := Bool × E

def Gauge.tester : Gauge → Tester
  | .ground Q => base Q
  | .plus a p => shift p.tester a.value (a.program p.tester)
  | .times a p => scale p.tester a.value a.program
  | .carry c p => shift p.tester c (fun D k => k D)

def Gauge.column : Gauge → List Action
  | .ground _ => []
  | .plus a p => (false,a.value)::p.column
  | .times a p => (true,a.value)::p.column
  | .carry c p => (false,c)::p.column

def Gauge.head : Gauge → E
  | .ground Q => Q
  | .plus _ p | .times _ p | .carry _ p => p.head

def Gauge.drawn (p : Gauge) := !p.column.isEmpty

def gaugeCode : Gauge → Nat
  | .ground Q => nodeCode 0 [code Q,0]
  | .plus a p => nodeCode 1 [code p.head,code ((false,a.value)::p.column),code a,gaugeCode p]
  | .times a p => nodeCode 2 [code p.head,code ((true,a.value)::p.column),code a,gaugeCode p]
  | .carry c p => nodeCode 3 [code p.head,code ((false,c)::p.column),code c,gaugeCode p]

instance : Pack Gauge := ⟨gaugeCode⟩

def aug (c : Action) (x : E) := if c.1 then E.mul c.2 x else E.add c.2 x
def transport (c : Action) (d : Line) :=
  if c.1 then Line.mul (.refl c.2) d else Line.add (.refl c.2) d

def Gauge.arg (p : Gauge) (x : E) := p.column.foldl (fun y c => aug c y) x
def Gauge.orient (p : Gauge) (d : Line) := p.column.foldl (fun l c => transport c l) d
def Gauge.view (p : Gauge) (v : E) := E.ap p.head (p.arg v)
def Gauge.witness (p : Gauge) := if p.drawn then E.abs 0 (p.view (.slot 0)) else p.head
def Gauge.endTree (p : Gauge) (v : E) := Tree.clash p.head (p.arg v)

theorem head_ok (p : Gauge) : p.head = p.tester.head := by
  induction p <;> simp_all [Gauge.head,Gauge.tester,shift,scale,base]

theorem arg_ok (p : Gauge) (v : E) : p.arg v = p.tester.arg v := by
  induction p generalizing v with
  | ground => rfl
  | plus a p ih => exact ih (.add a.value v)
  | times a p ih => exact ih (.mul a.value v)
  | carry c p ih => exact ih (.add c v)

theorem drawn_ok (p : Gauge) : p.drawn = p.tester.drawn := by cases p <;> rfl
theorem view_ok (p : Gauge) (x : E) : p.view x = p.tester.view x := by
  rw [Gauge.view,arg_ok,head_ok]; rfl
theorem end_ok (p : Gauge) (x : E) : p.endTree x = finishTest p.tester x := by
  rw [Gauge.endTree,arg_ok,head_ok]; rfl
theorem witness_ok (p : Gauge) : p.witness = p.tester.witness := by
  rw [Gauge.witness,drawn_ok,view_ok,head_ok]; rfl

end Numerals

open Numerals

def Rep.Term_value {t : X → Term} (h : Rep u t) : Rep u (fun x => (t x).value) :=
  Rep.extract h.out 1 _ (by
    intro x
    cases t x <;> simp [term_code,word,inspectNode,Term.value])

def Rep.Term_old {a b : X → E} {d : X → Line} (p : Rep u a) (q : Rep u b) (l : Rep u d) :
    Rep u (fun x => Term.old (a x) (b x) (d x)) := ⟨args3 0 q.out p.out l.out⟩
def Rep.Term_zero : Rep u (fun _ => Term.zero) := ⟨args1 1 (Rep.E_zero (u:=u)).out⟩
def Rep.Term_succ {a : X → Term} (p : Rep u a) :
    Rep u (fun x => Term.succ (a x)) := ⟨args2 2 p.Term_value.E_succ.out p.out⟩
def Rep.Term_add {a b : X → Term} (p : Rep u a) (q : Rep u b) :
    Rep u (fun x => Term.add (a x) (b x)) :=
  ⟨args3 3 (p.Term_value.E_add q.Term_value).out p.out q.out⟩
def Rep.Term_mul {a b : X → Term} (p : Rep u a) (q : Rep u b) :
    Rep u (fun x => Term.mul (a x) (b x)) :=
  ⟨args3 4 (p.Term_value.E_mul q.Term_value).out p.out q.out⟩

theorem gauge_code (p : Gauge) : code p = gaugeCode p := rfl

def Rep.Gauge_head {p : X → Gauge} (h : Rep u p) : Rep u (fun x => (p x).head) :=
  Rep.extract h.out 1 _ (by intro x; cases p x <;> simp [gauge_code,gaugeCode,inspectNode,Gauge.head])

def Rep.Gauge_column {p : X → Gauge} (h : Rep u p) : Rep u (fun x => (p x).column) :=
  Rep.extract h.out 2 _ (by intro x; cases p x <;>
    simp [gauge_code,gaugeCode,inspectNode,Gauge.column] <;> rfl)

def Rep.Gauge_drawn {p : X → Gauge} (h : Rep u p) : Rep u (fun x => (p x).drawn) :=
  h.Gauge_column.uncons.not

def Rep.Bool_false : Rep u (fun _ => false) := ⟨Static.K 0⟩
def Rep.Bool_true : Rep u (fun _ => true) := ⟨Static.K 1⟩

def Rep.Gauge_ground {a : X → E} (p : Rep u a) : Rep u (fun x => Gauge.ground (a x)) :=
  ⟨args2 0 p.out (Static.K 0)⟩

def Rep.Gauge_plus {a : X → Term} {p : X → Gauge} (v : Rep u a) (w : Rep u p) :
    Rep u (fun x => Gauge.plus (a x) (p x)) :=
  ⟨args4 1 w.Gauge_head.out
    (((Rep.Bool_false).pair v.Term_value).cons w.Gauge_column).out v.out w.out⟩

def Rep.Gauge_times {a : X → Term} {p : X → Gauge} (v : Rep u a) (w : Rep u p) :
    Rep u (fun x => Gauge.times (a x) (p x)) :=
  ⟨args4 2 w.Gauge_head.out
    (((Rep.Bool_true).pair v.Term_value).cons w.Gauge_column).out v.out w.out⟩

def Rep.Gauge_carry {a : X → E} {p : X → Gauge} (v : Rep u a) (w : Rep u p) :
    Rep u (fun x => Gauge.carry (a x) (p x)) :=
  ⟨args4 3 w.Gauge_head.out
    (((Rep.Bool_false).pair v).cons w.Gauge_column).out v.out w.out⟩

def Rep.Gauge_arg {p : X → Gauge} {v : X → E} (h : Rep u p) (t : Rep u v) :
    Rep u (fun x => (p x).arg (v x)) := by
  have z := Rep.ofInput (id : Action × E → Action × E)
  exact Rep.foldLeft aug (z.first.first.ifBit (z.first.second.E_mul z.second)
    (z.first.second.E_add z.second)) h.Gauge_column t

def Rep.Gauge_orient {p : X → Gauge} {v : X → Line} (h : Rep u p) (t : Rep u v) :
    Rep u (fun x => (p x).orient (v x)) := by
  have z := Rep.ofInput (id : Action × Line → Action × Line)
  exact Rep.foldLeft transport (z.first.first.ifBit
    (z.first.second.Line_refl.Line_mul z.second) (z.first.second.Line_refl.Line_add z.second))
    h.Gauge_column t

def Rep.Gauge_view {a : X → Gauge} {b : X → E}
    (ha : Rep u a) (hb : Rep u b) :
    Rep u (fun x => Gauge.view (a x) (b x)) := by
  simp only [Gauge.view]
  assemble_words

def Rep.Gauge_endTree {a : X → Gauge} {b : X → E}
    (ha : Rep u a) (hb : Rep u b) :
    Rep u (fun x => Gauge.endTree (a x) (b x)) := by
  simp only [Gauge.endTree]
  assemble_words

def Rep.Gauge_witness {p : X → Gauge} (h : Rep u p) :
    Rep u (fun x => (p x).witness) :=
  h.Gauge_drawn.ifBit ((Rep.K 0).E_abs (h.Gauge_view ((Rep.K 0).E_slot))) h.Gauge_head

#print axioms Rep.Gauge_arg
#print axioms Rep.Gauge_witness

end StockSponsor.Static
