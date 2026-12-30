import SourceProofTransport.Sponsor.StockSponsorNumFold
import SourceProofTransport.Automation.PackedSyntaxPlan
/-!
**Search terms** · structural primitive recursion | changing parameters |
typed subterm calls | twice changed binder scope | original formula codes

For each formula constructor a rule may choose new local data
independently for each call on an immediate subformula. The argument
is the literal source word, irrespective of the size of its translation.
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
open Aperture.Tier.RigidLazyCompiler
open StockIndexedSourcePRScope (srcField fieldRunSource testTag testTagRun srcTag tagRun)
open Z3Source (Ctx)

namespace TmRec

variable {J B : Type} [Pack J] [Pack B] {f : Tm → J → B}

theorem shape (a : Tm) : code a = SourceCodes.term a := rfl

def result (f : Tm → J → B) (q : Tm × J) := f q.1 q.2
def rank (q : Tm × J) := code q.1
def rel (f : Tm → J → B) := Below (code : Tm × J → Nat) rank (fun x => code (result f x))

abbrev Sub (f : Tm → J → B) (u : X → Nat) (r : X → Nat → Nat → Prop) (a : X → Tm) :=
  ∀ {j : X → J}, Rep u j → Task u r (fun x => f (a x) (j x))

def subcall {a b : X → Tm} {j : X → J} (_ : Rep u j) (p : Rep u a)
    (smaller : ∀ x, code (a x) < code (b x)) : Sub f u (fun x => rel f (b x,j x)) a :=
  fun {k} l => Task.call (p.pair l) _ (fun x => ⟨(a x,k x),smaller x,rfl,rfl⟩)

local macro "readKind" : tactic =>
  `(tactic| simp only [readTag,clock_code,pair_code,shape,SourceCodes.term,source_node,nodeCode])

declare_packed_syntax_plan Tm

def applyAt (op : Rules f) {a : X → Tm} {j : X → J} (t : Rep u a) (h : Rep u j) :
    Rep u (fun x => f (a x) (j x)) := Rep.ofCode (result f) (run op) (t.pair h)

#print axioms run
end TmRec

namespace FmRec

variable {J B : Type} [Pack J] [Pack B] {f : Fm → J → B}

theorem shape (a : Fm) : code a = SourceCodes.form a := rfl

def result (f : Fm → J → B) (q : Fm × J) := f q.1 q.2
def rank (q : Fm × J) := code q.1
def rel (f : Fm → J → B) := Below (code : Fm × J → Nat) rank (fun x => code (result f x))

abbrev Sub (f : Fm → J → B) (u : X → Nat) (r : X → Nat → Nat → Prop) (a : X → Fm) :=
  ∀ {j : X → J}, Rep u j → Task u r (fun x => f (a x) (j x))

def subcall {a b : X → Fm} {j : X → J} (_ : Rep u j) (p : Rep u a)
    (smaller : ∀ x, code (a x) < code (b x)) : Sub f u (fun x => rel f (b x,j x)) a :=
  fun {k} l => Task.call (p.pair l) _ (fun x => ⟨(a x,k x),smaller x,rfl,rfl⟩)

local macro "readKind" : tactic =>
  `(tactic| simp only [readTag,clock_code,pair_code,shape,SourceCodes.form,source_node,nodeCode])

declare_packed_syntax_plan Fm

def applyAt (op : Rules f) {a : X → Fm} {j : X → J} (t : Rep u a) (h : Rep u j) :
    Rep u (fun x => f (a x) (j x)) := Rep.ofCode (result f) (run op) (t.pair h)

#print axioms run
end FmRec

end StockSponsor.Static
