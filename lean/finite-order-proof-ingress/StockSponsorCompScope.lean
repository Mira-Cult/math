import StockSponsorIndProvider
import SourceProofTransport.Source.StockCompSetHistorical
import SourceProofTransport.Source.StockCompNatRender
/-!
**Search terms** · comprehension source projection | canonical witness |
original Good and Spec | positional branches

Only three fields are visible to these programs. In particular the
request word omits the source root, paths, provider and audit results.
The two additional explicit inputs are the element sort and the matrix.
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


/-- A projection, deliberately not an injective encoding of Request. -/
instance : Pack Request :=
  ⟨fun q => code (Scope.trace q.scope,q.context,q.target)⟩

def Rep.request {q : X → Request}
    (p : Rep u (fun x => Scope.trace (q x).scope))
    (c : Rep u (fun x => (q x).context))
    (a : Rep u (fun x => (q x).target)) : Rep u q :=
  ⟨(p.pair (c.pair a)).out⟩

def Rep.requestFields {q : X → Request} (p : Rep u q) :
    Rep u (fun x => (Scope.trace (q x).scope,(q x).context,(q x).target)) := ⟨p.out⟩

def Rep.Scope_trace {q : X → Request} (p : Rep u q) :
    Rep u (fun x => Scope.trace (q x).scope) := p.requestFields.first

def Rep.Request_context {q : X → Request} (p : Rep u q) :
    Rep u (fun x => (q x).context) := p.requestFields.second.first

def Rep.Request_target {q : X → Request} (p : Rep u q) :
    Rep u (fun x => (q x).target) := p.requestFields.second.second

def Rep.StockCompSourceEntrance_matrix {q : X → Request} {s : X → SortTy} {a : X → Fm}
    (p : Rep u q) (v : Rep u s) (h : Rep u a) :
    Rep u (fun x => StockCompSourceEntrance.matrix (q x) (s x) (a x)) :=
  (p.Scope_trace.under v h).change (fun _ => by rw [Scope.trace_eq]; rfl)

def Rep.StockCompGroundPlug_shell {a : X → SortTy} {b : X → E} {c : X → E}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) :
    Rep u (fun x => StockCompGroundPlug.shell (a x) (b x) (c x)) := by
  simp only [StockCompGroundPlug.shell]
  assemble_words

def Rep.StockCompGroundPlug_packRoof {a : X → Br} {b : X → SortTy} {c : X → E} {d : X → E}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) (hd : Rep u d) :
    Rep u (fun x => StockCompGroundPlug.packRoof (a x) (b x) (c x) (d x)) := by
  simp only [StockCompGroundPlug.packRoof,List.cons_append,List.nil_append]
  assemble_words

def Rep.StockCompSourceEntrance_g {a : X → SortTy}
    (ha : Rep u a) :
    Rep u (fun x => StockCompSourceEntrance.g (a x)) := by
  simp only [StockCompSourceEntrance.g]
  assemble_words

def Rep.StockCompSourceEntrance_w {a : X → Request} {b : X → SortTy} {c : X → Fm}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) :
    Rep u (fun x => StockCompSourceEntrance.w (a x) (b x) (c x)) := by
  simp only [StockCompSourceEntrance.w]
  assemble_words

def Rep.StockCompSourceEntrance_spec {a : X → Request} {b : X → SortTy} {c : X → Fm}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) :
    Rep u (fun x => StockCompSourceEntrance.spec (a x) (b x) (c x)) := by
  simp only [StockCompSourceEntrance.spec]
  assemble_words

def Rep.StockCompSourceEntrance_gd {a : X → Request} {b : X → SortTy} {c : X → Fm}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) :
    Rep u (fun x => StockCompSourceEntrance.gd (a x) (b x) (c x)) := by
  simp only [StockCompSourceEntrance.gd]
  assemble_words

def Rep.StockCompSourceEntrance_sh {a : X → Request} {b : X → SortTy} {c : X → Fm}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) :
    Rep u (fun x => StockCompSourceEntrance.sh (a x) (b x) (c x)) := by
  simp only [StockCompSourceEntrance.sh]
  assemble_words

def Rep.StockCompSourceEntrance_roof {a : X → Request} {b : X → SortTy} {c : X → Fm}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) :
    Rep u (fun x => StockCompSourceEntrance.roof (a x) (b x) (c x)) := by
  simp only [StockCompSourceEntrance.roof]
  assemble_words

def Rep.StockCompGoodRosters_goodRoof {a : X → Request} {b : X → SortTy} {c : X → Fm}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) :
    Rep u (fun x => StockCompGoodRosters.goodRoof (a x) (b x) (c x)) := by
  simp only [StockCompGoodRosters.goodRoof]
  assemble_words

def Rep.StockCompGoodRosters_b0 {a : X → Request} {b : X → SortTy} {c : X → Fm}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) :
    Rep u (fun x => StockCompGoodRosters.b0 (a x) (b x) (c x)) := by
  simp only [StockCompGoodRosters.b0]
  assemble_words

def Rep.StockCompGoodRosters_x {a : X → Request} {b : X → SortTy} {c : X → Fm}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) :
    Rep u (fun x => StockCompGoodRosters.x (a x) (b x) (c x)) := by
  simp only [StockCompGoodRosters.x]
  assemble_words

def Rep.StockCompGoodRosters_b1 {a : X → Request} {b : X → SortTy} {c : X → Fm}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) :
    Rep u (fun x => StockCompGoodRosters.b1 (a x) (b x) (c x)) := by
  simp only [StockCompGoodRosters.b1]
  assemble_words

def Rep.StockCompGoodRosters_F0 {a : X → Request} {b : X → SortTy} {c : X → Fm}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) :
    Rep u (fun x => StockCompGoodRosters.F0 (a x) (b x) (c x)) := by
  simp only [StockCompGoodRosters.F0]
  assemble_words

def Rep.StockCompGoodRosters_y {a : X → Request} {b : X → SortTy} {c : X → Fm}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) :
    Rep u (fun x => StockCompGoodRosters.y (a x) (b x) (c x)) := by
  simp only [StockCompGoodRosters.y]
  assemble_words

def Rep.StockCompGoodRosters_mX {a : X → Request} {b : X → SortTy} {c : X → Fm}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) :
    Rep u (fun x => StockCompGoodRosters.mX (a x) (b x) (c x)) := by
  simp only [StockCompGoodRosters.mX]
  assemble_words

def Rep.StockCompGoodRosters_mY {a : X → Request} {b : X → SortTy} {c : X → Fm}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) :
    Rep u (fun x => StockCompGoodRosters.mY (a x) (b x) (c x)) := by
  simp only [StockCompGoodRosters.mY]
  assemble_words

def Rep.StockCompGoodRosters_cross {a : X → Request} {b : X → SortTy} {c : X → Fm}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) :
    Rep u (fun x => StockCompGoodRosters.cross (a x) (b x) (c x)) := by
  simp only [StockCompGoodRosters.cross]
  assemble_words

def Rep.StockCompGoodRosters_fst {a : X → Request} {b : X → SortTy} {c : X → Fm}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) :
    Rep u (fun x => StockCompGoodRosters.fst (a x) (b x) (c x)) := by
  simp only [StockCompGoodRosters.fst]
  assemble_words

def Rep.StockCompGoodRosters_snd {a : X → Request} {b : X → SortTy} {c : X → Fm}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) :
    Rep u (fun x => StockCompGoodRosters.snd (a x) (b x) (c x)) := by
  simp only [StockCompGoodRosters.snd]
  assemble_words

def Rep.StockCompGoodRosters_pair {a : X → Request} {b : X → SortTy} {c : X → Fm}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) :
    Rep u (fun x => StockCompGoodRosters.pair (a x) (b x) (c x)) := by
  simp only [StockCompGoodRosters.pair]
  assemble_words

def Rep.StockCompGoodRosters_bare {a : X → Request} {b : X → SortTy} {c : X → Fm}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) :
    Rep u (fun x => StockCompGoodRosters.bare (a x) (b x) (c x)) := by
  simp only [StockCompGoodRosters.bare]
  assemble_words

def Rep.StockCompGoodRosters_F {a : X → Request} {b : X → SortTy} {c : X → Fm}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) :
    Rep u (fun x => StockCompGoodRosters.F (a x) (b x) (c x)) := by
  simp only [StockCompGoodRosters.F]
  assemble_words

def Rep.StockCompGoodRosters_C {a : X → Request} {b : X → SortTy} {c : X → Fm} {d : X → Bool}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) (hd : Rep u d) :
    Rep u (fun x => StockCompGoodRosters.C (a x) (b x) (c x) (d x)) := by
  simp only [StockCompGoodRosters.C]
  apply Rep.ifBit
  all_goals assemble_words

def Rep.StockCompGoodRosters_l {a : X → Request} {b : X → SortTy} {c : X → Fm} {d : X → Bool}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) (hd : Rep u d) :
    Rep u (fun x => StockCompGoodRosters.l (a x) (b x) (c x) (d x)) := by
  simp only [StockCompGoodRosters.l]
  apply Rep.ifBit
  all_goals assemble_words

def Rep.StockCompGoodRosters_u {a : X → Request} {b : X → SortTy} {c : X → Fm} {d : X → Bool}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) (hd : Rep u d) :
    Rep u (fun x => StockCompGoodRosters.u (a x) (b x) (c x) (d x)) := by
  simp only [StockCompGoodRosters.u]
  apply Rep.ifBit
  all_goals assemble_words

def Rep.StockCompGoodRosters_bodyX {a : X → Request} {b : X → SortTy} {c : X → Fm} {d : X → Bool}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) (hd : Rep u d) :
    Rep u (fun x => StockCompGoodRosters.bodyX (a x) (b x) (c x) (d x)) := by
  simp only [StockCompGoodRosters.bodyX]
  assemble_words

def Rep.StockCompGoodRosters_bodyY {a : X → Request} {b : X → SortTy} {c : X → Fm} {d : X → Bool}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) (hd : Rep u d) :
    Rep u (fun x => StockCompGoodRosters.bodyY (a x) (b x) (c x) (d x)) := by
  simp only [StockCompGoodRosters.bodyY]
  assemble_words

def Rep.StockCompGoodRosters_D {a : X → Request} {b : X → SortTy} {c : X → Fm} {d : X → Bool}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) (hd : Rep u d) :
    Rep u (fun x => StockCompGoodRosters.D (a x) (b x) (c x) (d x)) := by
  simp only [StockCompGoodRosters.D,List.cons_append,List.nil_append]
  assemble_words

def Rep.StockCompGoodRosters_Lo {a : X → Request} {b : X → SortTy} {c : X → Fm} {d : X → Bool}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) (hd : Rep u d) :
    Rep u (fun x => StockCompGoodRosters.Lo (a x) (b x) (c x) (d x)) := by
  simp only [StockCompGoodRosters.Lo]
  assemble_words

def Rep.StockCompGoodRosters_Hi {a : X → Request} {b : X → SortTy} {c : X → Fm} {d : X → Bool}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) (hd : Rep u d) :
    Rep u (fun x => StockCompGoodRosters.Hi (a x) (b x) (c x) (d x)) := by
  simp only [StockCompGoodRosters.Hi]
  assemble_words

def Rep.StockCompLiteralJoin_arms {a : X → Request} {b : X → SortTy} {c : X → Fm} {d : X → Bool} {e : X → Tree} {f : X → Tree}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) (hd : Rep u d) (he : Rep u e) (hf : Rep u f) :
    Rep u (fun x => StockCompLiteralJoin.arms (a x) (b x) (c x) (d x) (e x) (f x)) := by
  simp only [StockCompLiteralJoin.arms]
  assemble_words

def Rep.StockCompLiteralJoin_good {a : X → Request} {b : X → SortTy} {c : X → Fm} {d : X → Tree} {e : X → Tree} {f : X → Tree} {g : X → Tree}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) (hd : Rep u d) (he : Rep u e) (hf : Rep u f) (hg : Rep u g) :
    Rep u (fun x => StockCompLiteralJoin.good (a x) (b x) (c x) (d x) (e x) (f x) (g x)) := by
  simp only [StockCompLiteralJoin.good]
  assemble_words

def Rep.StockCompLiteralJoin_pack {a : X → Request} {b : X → SortTy} {c : X → Fm} {d : X → Tree}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) (hd : Rep u d) :
    Rep u (fun x => StockCompLiteralJoin.pack (a x) (b x) (c x) (d x)) := by
  simp only [StockCompLiteralJoin.pack]
  assemble_words

#print axioms Rep.StockCompLiteralJoin_pack
#print axioms Rep.StockCompLiteralJoin_good

end StockSponsor.Static
