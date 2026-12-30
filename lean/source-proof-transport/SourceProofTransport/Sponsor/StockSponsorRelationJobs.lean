import SourceProofTransport.Sponsor.StockSponsorRelationSolve
/-!
**Search terms** · primitive recursive relation expansion | bounded mutual
recursion | mixed variance | diagonal multiplicity | arbitrary sort height

The active descriptor can shrink while a second descriptor grows via
symmetry/transitivity. Charge seven units for one layer of the former
and three for one layer of the latter. A set opening resets the second
descriptor to a read, one sort lower. Only the launch bound is executed.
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

open StockSetRefutePass (CodeRoof)

def Task.ifBit [Pack A] {b : X → Bool} {p q : X → A} (flag : Rep u b)
    (yes : Task u r p) (no : Task u r q) :
    Task u r (fun x => if b x then p x else q x) := by
  refine branch (.either flag.out.pr no.box yes.box) ?_
  intro x
  cases e : b x
  · exact Branch.first (by rw [flag.out.run,e]; rfl) (no.holds x)
  · exact Branch.second (by rw [flag.out.run,e]; exact Nat.one_ne_zero) (yes.holds x)

namespace Relate

inductive Job where
  | ask (s : SortTy) (l : Bool) (a : Need)
  | move (d : D) (s : SortTy) (l : Bool) (v : Link)

def key : Job → Nat
  | .ask s l a => encode 0 (code (s,l,a))
  | .move d s l v => encode 1 (code (d,s,l,v))

instance : Pack Job := ⟨key⟩
theorem job_code (j : Job) : code j = key j := rfl

def scale (s : SortTy) := budget 3 s.level + 1

def weight : Job → Nat
  | .ask s _ a => scale s * (3*a.d.ht+2)
  | .move d s _ v => scale s * (7*d.ht + 3*v.q.ht + 2)

theorem descend (s : SortTy) (h : Nat) :
    scale s * (7*h + 3*1 + 2) < scale (.set s) * (3*h+2) := by
  have pos : 0 < scale s := Nat.succ_pos _
  have a : scale s * (7*h + 3*1 + 2) < scale s * (3*(3*h+2)) :=
    Nat.mul_lt_mul_of_pos_left (by omega) pos
  rw [← Nat.mul_assoc] at a
  exact Nat.lt_of_lt_of_le a (Nat.mul_le_mul_right _ (by
    simp only [scale,SortTy.level,budget]; omega))

def result : Job → Nat
  | .ask s l a => code (solve l s a)
  | .move d s l v => code (travel (solve l s) s d v)

def rel := Below (code : Job → Nat) weight result

variable {s : X → SortTy} {l : X → Bool} {a : X → Need} {d : X → D} {z : X → Link}

def ask (j : X → Job) (p : Rep u s) (h : Rep u l) (k : Rep u a)
    (lt : ∀ x, weight (.ask (s x) (l x) (a x)) < weight (j x)) :
    Task u (fun x => rel (j x)) (fun x => solve (l x) (s x) (a x)) :=
  Task.call (show Rep u (fun x => Job.ask (s x) (l x) (a x)) from
    ⟨(K 0).zip (p.pair (h.pair k)).out⟩) _
    (fun x => ⟨_,lt x,rfl,rfl⟩)

def walk (j : X → Job) (f : Rep u d) (p : Rep u s) (h : Rep u l) (k : Rep u z)
    (lt : ∀ x, weight (.move (d x) (s x) (l x) (z x)) < weight (j x)) :
    Task u (fun x => rel (j x)) (fun x => travel (solve (l x) (s x)) (s x) (d x) (z x)) :=
  Task.call (show Rep u (fun x => Job.move (d x) (s x) (l x) (z x)) from
    ⟨(K 1).zip (f.pair (p.pair (h.pair k))).out⟩) _
    (fun x => ⟨_,lt x,rfl,rfl⟩)

def natIn (x : Bool × Need) : Job := .ask .nat x.1 x.2
def setIn (x : SortTy × Bool × Need) : Job := .ask (.set x.1) x.2.1 x.2.2

def natCase : Clause (fun x => code (natIn x)) (fun x => rel (natIn x))
    (fun x => result (natIn x)) := by
  let z : Rep (fun x => code (natIn x)) (fun x => (SortTy.nat,x)) :=
    Rep.answer (fun _ => 0) _
  let a := z.second.second
  exact (Rep.Relate_nat z.second.first a.Need_good a.Need_d a.Need_roof).into

def setCase : Clause (fun x => code (setIn x)) (fun x => rel (setIn x))
    (fun x => result (setIn x)) := by
  let z : Rep (fun x => code (setIn x)) (fun x => (SortTy.set x.1,x.2)) :=
    Rep.answer (fun _ => 0) _
  have t : Rep (fun x => code (setIn x)) (fun x => x.1) :=
    ⟨(z.first.out.minus (K 1)).change (fun _ => Nat.add_sub_cancel _ _)⟩
  have l := z.second.first
  have a := z.second.second
  have j := Rep.Relate_cover t a
  have left := walk setIn a.Need_d t l j.Relate_goLeft (fun x => descend x.1 x.2.2.d.ht)
  have right := walk setIn a.Need_d t l j.Relate_goRight (fun x => descend x.1 x.2.2.d.ht)
  have both := left.thenBoth right fun g u v => Rep.Relate_shelter (j.via id g) u v
  exact both.term

variable {a b : X → E}
def opening (j : X → Job) (p : Rep u s) (l' : Rep u l)
    (h : Rep u a) (k : Rep u b) (f : Rep u z)
    (lt : ∀ x, scale (s x) * (3*(z x).q.ht + 2) < weight (j x)) :
    Task u (fun x => rel (j x)) (fun x =>
      viaOpen (solve (l x) (s x)) (s x) (a x) (b x) (z x)) :=
  (ask j p l' (Rep.Relate_openAsk p h k f) lt).endWith fun g y =>
    Rep.Relate_openPart (p.via id g) (h.via id g) (k.via id g) (f.via id g) y

def pointing (j : X → Job) (p : Rep u s) (l' : Rep u l)
    (h : Rep u a) (k : Rep u b) (f : Rep u z)
    (lt : ∀ x, scale (s x) * (3*(z x).q.ht + 2) < weight (j x)) :
    Task u (fun x => rel (j x)) (fun x =>
      viaPoint (solve (l x) (s x)) (s x) (a x) (b x) (z x)) :=
  (ask j p l' (Rep.Relate_pointAsk p h k f) lt).endWith fun g y =>
    Rep.Relate_pointPart (p.via id g) (h.via id g) (k.via id g) (f.via id g) y

#print axioms setCase
end Relate
end StockSponsor.Static
