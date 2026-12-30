import SourceProofTransport.Sponsor.StockSponsorIndStep
/-!
**Search terms** · both directional induction transports | preassembled source proof |
induction invariant | no cached tree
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

open StockIndMatrixEnvelope (instBody WBody Cov SiteHole Prepared plugAt finish stepCase)
open StockIndPrepareTotal (blueprint outerRoof invRoof)
open StockPALeavesSymbolicThree (testBody invMatrix stepBody numberZero)
open StockPALeavesSymbolicSix (stepRaw)


namespace Induction

def branch (l : Scope) (c : Ctx) (B : Br) (φ : Fm) (P a b : E) (d : Line) (C : Br) : Tree :=
  let W := E.abs 0 (WBody P)
  let wa := E.ap W a
  let wb := E.ap W b
  let na := E.number a
  let nb := E.number b
  let pa := instBody P a
  let pb := instBody P b
  let F := neg (.conj nb pb)::pos na::pos pa::pos (.conj na pa)::rightF wa wb C
  let D := neg pb::F
  let out := build φ (induct l c B a b D d,D)
  impF wa wb (.betaT 0 (WBody P) a
    (.andT na pa (.betaF 0 (WBody P) b
      (.andF nb pb (numberFrom (neg nb::F) a b d) out))))

def invariant (l : Scope) (c : Ctx) (B : Br) (φ : Fm) (P : E) (C : Br) : Tree :=
  let W := E.abs 0 (WBody P)
  let raw := invMatrix W
  let n := bound C
  let a := E.p 0 n
  let raw' := E.plug a 1 raw
  let D := neg (.all 0 raw') :: C
  let j := bound D
  let b := E.p 0 j
  let f := E.arr (.ap W a) (.ap W b)
  let g := E.arr (.ap W b) (.ap W a)
  let e := E.eq a b
  let I := E.conj f g
  let F := rightF e I (neg (E.arr e I) :: D)
  .fresh 0 (.all 0 raw) n (.fresh 0 raw' j
    (impF e I (.andF f g
      (branch l c B φ P a b (.hyp a b) (neg f :: F))
      (branch l c B φ P b a (.sym (.hyp a b)) (neg g :: F)))))

def outer (P S Z : E) (C : Br) : Br :=
  let Step := E.all 0 (E.arr (.number (.slot 0)) (E.arr P S))
  let Goal := E.all 0 (E.arr (.number (.slot 0)) P)
  rightF Step Goal (rightF Z (E.arr Step Goal) C)

def guard (P S Z : E) (C : Br) : Br :=
  let F := outer P S Z C
  let a := E.p 0 (bound F)
  let na := E.number a
  let pa := instBody P a
  let H := rightF na pa (neg (E.arr na pa) :: F)
  let w := E.abs 0 (WBody P)
  let G := E.conj (E.invariant w) (E.induct w)
  let m := E.ap w a
  leftT G m (pos (E.arr G m) :: H)

def assemble (l : Scope) (c : Ctx) (φ : Fm) (P S Z : E) (T : Tree) (C : Br) : Tree :=
  let Step := E.all 0 (E.arr (.number (.slot 0)) (E.arr P S))
  let Raw := E.arr (.number (.slot 0)) P
  let Goal := E.all 0 Raw
  let F := outer P S Z C
  let n := bound F
  let a := E.p 0 n
  let na := E.number a
  let pa := instBody P a
  let H := rightF na pa (neg (E.arr na pa) :: F)
  let body := WBody P
  let w := E.abs 0 body
  let i := E.invariant w
  let j := E.induct w
  let g := E.conj i j
  let m := E.ap w a
  let V := pos (E.arr g m) :: H
  let B := guard P S Z C
  let yes := Tree.betaT 0 body a (.andT na pa
    (StockCanonicalSpec.identity pa (pos na :: pos pa :: pos (.conj na pa) :: rightT g m V)))
  let both := Tree.andF i j (invariant l c C φ P (neg i :: B)) T
  impF Z (E.arr Step Goal) (impF Step Goal
    (.fresh 0 Raw n (impF na pa (.allT 1 (testBody a) w (impT g m both yes)))))

def matrix (l : Scope) (φ : Fm) : E := form (enter l.names .nat) φ

def whole (l : Scope) (c : Ctx) (φ : Fm) (P S Z : E) (C : Br) : Tree :=
  let T := step l.names P S (neg (.induct (.abs 0 (WBody P))) :: guard P S Z C)
  assemble l c φ P S Z T C

end Induction

def Provider.ind (l : Scope) (c : Ctx) (φ : Fm) (C : Br) : Tree :=
  Induction.whole l c φ (Induction.matrix l φ) (Induction.matrix l φ.substSucc)
    (form l.names (φ.subst .nat 0 (.num .zero))) C

set_option maxHeartbeats 600000

def Rep.Induction_branch {a : X → Scope} {b : X → Ctx} {c : X → Br} {d : X → Fm} {e : X → E} {f : X → E} {g : X → E} {j : X → Line} {k : X → Br}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) (hd : Rep u d) (he : Rep u e) (hf : Rep u f) (hg : Rep u g) (hj : Rep u j) (hk : Rep u k) :
    Rep u (fun x => Induction.branch (a x) (b x) (c x) (d x) (e x) (f x) (g x) (j x) (k x)) := by
  simp only [Induction.branch]
  assemble_words

def Rep.Induction_invariant {a : X → Scope} {b : X → Ctx} {c : X → Br} {d : X → Fm} {e : X → E} {f : X → Br}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) (hd : Rep u d) (he : Rep u e) (hf : Rep u f) :
    Rep u (fun x => Induction.invariant (a x) (b x) (c x) (d x) (e x) (f x)) := by
  simp only [Induction.invariant]
  assemble_words

def Rep.Induction_outer {a : X → E} {b : X → E} {c : X → E} {d : X → Br}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) (hd : Rep u d) :
    Rep u (fun x => Induction.outer (a x) (b x) (c x) (d x)) := by
  simp only [Induction.outer]
  assemble_words

def Rep.Induction_guard {a : X → E} {b : X → E} {c : X → E} {d : X → Br}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) (hd : Rep u d) :
    Rep u (fun x => Induction.guard (a x) (b x) (c x) (d x)) := by
  simp only [Induction.guard]
  assemble_words

def Rep.Induction_assemble {a : X → Scope} {b : X → Ctx} {c : X → Fm} {d : X → E} {e : X → E} {f : X → E} {g : X → Tree} {j : X → Br}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) (hd : Rep u d) (he : Rep u e) (hf : Rep u f) (hg : Rep u g) (hj : Rep u j) :
    Rep u (fun x => Induction.assemble (a x) (b x) (c x) (d x) (e x) (f x) (g x) (j x)) := by
  simp only [Induction.assemble]
  assemble_words

def Rep.Induction_matrix {a : X → Scope} {b : X → Fm}
    (ha : Rep u a) (hb : Rep u b) :
    Rep u (fun x => Induction.matrix (a x) (b x)) := by
  exact ha.under Rep.sortNat hb

def Rep.Induction_whole {a : X → Scope} {b : X → Ctx} {c : X → Fm} {d : X → E} {e : X → E} {f : X → E} {g : X → Br}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) (hd : Rep u d) (he : Rep u e) (hf : Rep u f) (hg : Rep u g) :
    Rep u (fun x => Induction.whole (a x) (b x) (c x) (d x) (e x) (f x) (g x)) := by
  simp only [Induction.whole]
  assemble_words

def Rep.Provider_ind {a : X → Scope} {b : X → Ctx} {c : X → Fm} {d : X → Br}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) (hd : Rep u d) :
    Rep u (fun x => Provider.ind (a x) (b x) (c x) (d x)) := by
  simp only [Provider.ind]
  assemble_words

#print axioms Rep.Provider_ind
end StockSponsor.Static
