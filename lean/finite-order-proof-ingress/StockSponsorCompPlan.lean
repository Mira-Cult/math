import StockSponsorCompScope
/-!
**Search terms** · source-generated comprehension budget | impredicative matrix |
canonical Good at both signs | higher order read and duality

The occurrence read in both signs is the original cross. Reversal
changes the orientation of the ordered frame, including the captured
cells. It does not select a new occurrence by searching formula codes.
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

open StockIndexedCutTree (Frame Row Role Read)
open StockIndexedCutTree.Full (ILine ITree)
open StockIndexedCutTree.Full.Lift (firstRead chooseRead annotateLine annotateTree rewriteLine)
open StockLogicalBase (embed)
open StockIndexedCutTree renaming bracket → rows

open StockTheoryLeafEnvelope (Root Sealed construct Reply Kit)
open StockLazyShellLocal (Handle Leaf)
open StockPreparedReady (prepareStart Installed)
open StockRetainedTheory (constructRetained constructExact)
open StockAllTheoryReadyUnified (policy)
variable {R : Root} {k : Nat} {F : Frame} {h : Handle R k F}

open Z3Source (Ctx)
open StockTheoryLeafEnvelope (nominal Binder)
open StockRetainedTheory (produce)
open StockPALeavesSymbolicThree (impF impT rightF leftT numberFrom)
open StockPALeavesSymbolicSix (rightT)
variable {path : List Nat}

open StockNatMatrixCov (NumPlan NatPair)
open StockTheoryNatCovKits (selfLayout)
open StockScopedLinkedNumber (Layout)
open StockNatPairHistorical (leftRoof rightRoof)

open StockNatMatrixCov (Cell selfBasis selfCell Basis)
open Relate (D)

open Matrix

open StockTheoryLeafEnvelope (Request Cursor guardPorts reserveAt)
open StockHigherSetInitialNat (keys)
open StockIndInitialNumbers renaming recipe → cellRecipe
open StockIndOriginalGuardTable (old)
open StockNatMatrixCov (GuardCell)

open StockCompSourceEntrance (Original original)
open StockCompGoodRosters (Lo Hi)
open StockCompGroundPlug (shell packRoof)
open StockSealedRelationTermSelf (relBody)

open StockCompGoodRosters (x y)
open StockCompNatDirections (observed)


namespace Comprehension

def loop (d : D) (v : Bool) := if v then D.chain d (.flip d) else D.chain (.flip d) d

def duty (r : Request) (t : SortTy) (a : Fm) (v : Bool) :=
  let d := D.read (x r t a) (y r t a)
  Relate.solve false t ⟨loop d v,true,Lo r t a v⟩

def directed (H : View) (v : Bool) := if v then H.rev else H

def nat (r : Request) (a : Fm) (v : Bool) : Tree :=
  let C := observed r a v
  let H := change (Scope.trace r.scope) r.context r.target (x r .nat a) (y r .nat a) C
  build a (directed H v,C)

def higher (r : Request) (t : SortTy) (a : Fm) (v : Bool) : Tree :=
  let H := beginSet (Scope.trace r.scope) r.context t (x r (.set t) a) (y r (.set t) a)
  build a (directed H v,Hi r (.set t) a v)

def cov (r : Request) (t : SortTy) (a : Fm) (v : Bool) : Tree :=
  if t = .nat then Provider.wrap (x r t a) (y r t a) (nat r a v)
  else higher r (below t) a v

end Comprehension

def Provider.comp (r : Request) (t : SortTy) (a : Fm) :=
  StockCompLiteralJoin.pack r t a (StockCompLiteralJoin.good r t a
    (Comprehension.duty r t a false) (Comprehension.cov r t a false)
    (Comprehension.duty r t a true) (Comprehension.cov r t a true))

def Rep.StockCompNatDirections_observed {q : X → Request} {a : X → Fm} {v : X → Bool}
    (p : Rep u q) (h : Rep u a) (d : Rep u v) :
    Rep u (fun x => observed (q x) (a x) (v x)) := by
  simp only [observed,StockCompNatDirections.four,List.cons_append,List.nil_append]
  assemble_words

def Rep.Comprehension_loop {a : X → D} {b : X → Bool}
    (ha : Rep u a) (hb : Rep u b) :
    Rep u (fun x => Comprehension.loop (a x) (b x)) := by
  simp only [Comprehension.loop]
  apply Rep.ifBit
  all_goals assemble_words

def Rep.Comprehension_duty {a : X → Request} {b : X → SortTy} {c : X → Fm} {d : X → Bool}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) (hd : Rep u d) :
    Rep u (fun x => Comprehension.duty (a x) (b x) (c x) (d x)) := by
  simp only [Comprehension.duty]
  assemble_words

def Rep.Comprehension_directed {a : X → View} {b : X → Bool}
    (ha : Rep u a) (hb : Rep u b) :
    Rep u (fun x => Comprehension.directed (a x) (b x)) := by
  simp only [Comprehension.directed]
  apply Rep.ifBit
  all_goals assemble_words

def Rep.Comprehension_nat {a : X → Request} {b : X → Fm} {c : X → Bool}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) :
    Rep u (fun x => Comprehension.nat (a x) (b x) (c x)) := by
  simp only [Comprehension.nat]
  assemble_words

def Rep.Comprehension_higher {a : X → Request} {b : X → SortTy} {c : X → Fm} {d : X → Bool}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) (hd : Rep u d) :
    Rep u (fun x => Comprehension.higher (a x) (b x) (c x) (d x)) := by
  simp only [Comprehension.higher]
  assemble_words

def Rep.Comprehension_cov {a : X → Request} {b : X → SortTy} {c : X → Fm} {d : X → Bool}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) (hd : Rep u d) :
    Rep u (fun x => Comprehension.cov (a x) (b x) (c x) (d x)) := by
  simp only [Comprehension.cov]
  apply Rep.ifSort
  all_goals assemble_words

def Rep.Provider_comp {a : X → Request} {b : X → SortTy} {c : X → Fm}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) :
    Rep u (fun x => Provider.comp (a x) (b x) (c x)) := by
  simp only [Provider.comp]
  assemble_words

#print axioms Rep.Provider_comp
end StockSponsor.Static
