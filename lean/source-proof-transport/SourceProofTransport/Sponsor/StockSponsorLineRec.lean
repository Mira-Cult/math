import SourceProofTransport.Sponsor.StockSponsorFormRec
import SourceProofTransport.Automation.PackedSyntaxPlan
/-!
**Search terms** · primitive recursion on retained arithmetic proof lines |
typed subterm clause | inherited data | exact compiler substitution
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

namespace LineRec

variable {J B : Type} [Pack J] [Pack B] {f : Line → J → B}

theorem shape (a : Line) : code a = lineCode a := rfl

def result (f : Line → J → B) (q : Line × J) := f q.1 q.2
def rank (q : Line × J) := code q.1
def rel (f : Line → J → B) := Below (code : Line × J → Nat) rank (fun x => code (result f x))

abbrev Sub (f : Line → J → B) (u : X → Nat) (r : X → Nat → Nat → Prop) (a : X → Line) :=
  ∀ {j : X → J}, Rep u j → Task u r (fun x => f (a x) (j x))

def subcall {a b : X → Line} {j : X → J} (_ : Rep u j) (p : Rep u a)
    (smaller : ∀ x, code (a x) < code (b x)) : Sub f u (fun x => rel f (b x,j x)) a :=
  fun {k} l => Task.call (p.pair l) _ (fun x => ⟨(a x,k x),smaller x,rfl,rfl⟩)

local macro "readKind" : tactic =>
  `(tactic| simp only [readTag,clock_code,pair_code,shape,lineCode,nodeCode])

declare_packed_syntax_plan Line

def applyAt (op : Rules f) {a : X → Line} {j : X → J} (t : Rep u a) (h : Rep u j) :
    Rep u (fun x => f (a x) (j x)) := Rep.ofCode (result f) (run op) (t.pair h)

#print axioms run
end LineRec

end StockSponsor.Static
