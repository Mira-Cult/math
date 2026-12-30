import SourceProofTransport.Sponsor.StockSponsorStaticRows

/-!
**Search terms** · typed recursive clause | smaller site | typed return |
same source projection | direct expression synthesis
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

variable [Pack A] [Pack B] [Pack C] {a : X → A} {b : X → B} {c : X → C}

structure Task {X : Type} (u : X → Nat) (r : X → Nat → Nat → Prop)
    {A : Type} [Pack A] (f : X → A) where
  term : Clause u r (fun x => code (f x))

def Rep.finish (p : Rep u a) : Task u r a := ⟨p.into⟩
def Task.box (p : Task u r a) := p.term.box
theorem Task.holds (p : Task u r a) (x : X) : p.box.Holds (u x) (r x) (code (a x)) :=
  p.term.holds x

def Task.call (p : Rep u a) (ans : X → B)
    (h : ∀ x, r x (code (a x)) (code (ans x))) : Task u r ans := ⟨p.here h⟩

def Task.bind (p : Task u r a) (tail : ∀ {s}, Calc s u → Rep s a → Task s r b) :
    Task u r b :=
  ⟨p.term.bind (tail ((input (fun x => encode (u x) (code (a x)))).fst) (Rep.answer u a)).term⟩

def Task.endWith (p : Task u r a) (tail : ∀ {s}, Calc s u → Rep s a → Rep s b) :
    Task u r b := p.bind (fun g h => (tail g h).finish)

def Task.thenBoth (p : Task u r a) (q : Task u r b)
    (tail : ∀ {s}, Calc s u → Rep s a → Rep s b → Rep s c) :
    Task u r c :=
  p.bind (fun z a =>
    (show Task _ r b from ⟨q.term.before id z⟩).endWith fun y b =>
      tail (z.before id y) (a.via id y) b)

def combine [Pack Y] (rank : X → Nat) (value : X → Y) (height : Calc u rank)
    (f : Task u (Below u rank (fun x => code (value x))) value) :
    Rep u value := ⟨close f.term height⟩

def branch (b : Branch) (proof : ∀ x, b.Holds (u x) (r x) (code (a x))) :
    Task u r a := ⟨⟨b.entry,b.turn,b.bound,proof⟩⟩

def readTag (p : PR 1) : PR 1 := hd p

theorem read_tag {p : PR 1} {s k : Nat} {xs : List Nat} (e : unary p s = nodeCode k xs) :
    unary (readTag p) s = k := by simp only [readTag,clock_code,e,nodeCode]

#print axioms Task.thenBoth

end StockSponsor.Static
