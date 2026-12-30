import SourceProofTransport.Sponsor.StockSponsorFormRec
import SourceProofTransport.Automation.PackedSyntaxPlan
/-!
**Search terms** · primitive recursion on retained public proof trees |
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

namespace TreeRec

variable {J B : Type} [Pack J] [Pack B] {f : Tree → J → B}

theorem shape (a : Tree) : code a = treeCode a := rfl

def result (f : Tree → J → B) (q : Tree × J) := f q.1 q.2
def rank (q : Tree × J) := code q.1
def rel (f : Tree → J → B) := Below (code : Tree × J → Nat) rank (fun x => code (result f x))

abbrev Sub (f : Tree → J → B) (u : X → Nat) (r : X → Nat → Nat → Prop) (a : X → Tree) :=
  ∀ {j : X → J}, Rep u j → Task u r (fun x => f (a x) (j x))

def subcall {a b : X → Tree} {j : X → J} (_ : Rep u j) (p : Rep u a)
    (smaller : ∀ x, code (a x) < code (b x)) : Sub f u (fun x => rel f (b x,j x)) a :=
  fun {k} l => Task.call (p.pair l) _ (fun x => ⟨(a x,k x),smaller x,rfl,rfl⟩)

local macro "readKind" : tactic =>
  `(tactic| simp only [readTag,clock_code,pair_code,shape,treeCode,nodeCode])

declare_packed_syntax_plan Tree

def applyAt (op : Rules f) {a : X → Tree} {j : X → J} (t : Rep u a) (h : Rep u j) :
    Rep u (fun x => f (a x) (j x)) := Rep.ofCode (result f) (run op) (t.pair h)

#print axioms run
end TreeRec

end StockSponsor.Static
