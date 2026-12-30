import StockSponsorSeatWords
import SourceProofTransport.Indexed.StockIndexedSourcePRSupportRoot
/-!
**Search terms** · original Pf to initial budget | root address compiler |
arbitrary inferred sequent | full open word | exact closed Bill |
uniform finite support | Zω

The two public inputs are alternatives. A context and proof use the old
SourceCodes.root. A bare proof uses SourceCodes.proof, for which the
finite support theorem chooses the same empty context as inferOmega.
No ambient frame, height, witness or valuation is a numerical input.
-/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.Static
open Aperture.Bridge (PR test)
open Aperture.Batch (encode decode decoded)
open Aperture.Code (unary one two left right pair inc pred constant consCode hd tl
  chooseZero eqIf ltIf add sub)
open Aperture.Tier.RigidLazyCompiler.SourceCodes (proof nodeArgSmaller)
open StockIndexedUnifiedPRScaffold (vec nodeCode)
open StockIndexedUnifiedPRArithmetic (inspectWord inspectVec inspectNode)
open Z3Source (SortTy NumTm Tm Fm Pf Seq Ctx Site infer)
open RichGentzen RichGentzen.Signed
open StockIndexedCutTree (Frame Role Read Row ThinMap)
open StockIndexedCutTree renaming bracket → rows
open StockTheoryLeafEnvelope (Root Cursor nominal move moveWith seek asRule)
open StockLazyShellLocal (Handle Origin hdr)
open StockLazyUnifiedFront (Code Head originalHead revealHead)
open StockLazyLogicalPlan (routeIndices)
open Occurrence (locate key target output)

variable {X Y Z A B : Type} {u v w : X → Nat} {r : X → Nat → Nat → Prop}
variable {R : Root} {k : Nat} {F D P : Frame} {h : Handle R k F}

open StockArithmeticTerminal (bad badRoof)
open StockIndexedUnifiedPRRawBad (rawBadPR badFromWord)
open StockIndexedUnifiedPRPaint (termWord)
open StockIndexedUnifiedFiniteWords (signWord)
open Erase (sinkArg seatArg seatAll)
open StockLazyShellLocal (canonicalRoot rootHandle)


open StockIndexedUnifiedBadTotal (contradiction source01)
open StockIndexedSourcePRSupportRoot (supportRoot exactSupportRoot)
open Aperture.Tier.RigidLazyCompiler.SourceCodes (root)
open StockIndexedSourcePRScope (packVec)

def proofAt : Rep root Root.original :=
  Rep.extract (input _) 1 _ (by intro r; rw [root,packVec,inspectVec]; rfl)

def contextAt : Rep root Root.context :=
  Rep.extract (input _) 0 _ (by
    intro r; rw [root,packVec,packVec,ns_eq,inspectVec]; rfl)

def addressPR : PR 1 :=
  (proofAt.pair (contextAt.pair (Rep.nil (A:=SortTy × E)))).out.pr

theorem address_exact (r : Root) :
    unary addressPR (root r) = code (r.original,r.context,([] : Scope)) :=
  (proofAt.pair (contextAt.pair (Rep.nil (A:=SortTy × E)))).out.run r

def fromRoot (p : PR 1) : PR 1 := one p addressPR

theorem root_run {v : Occurrence → Nat} (f : Calc key v)
    (r : Root) (hk : 1 < r.context.length) (q : Seq) (ok : infer r.context r.original = some q) :
    unary (fromRoot f.pr) (root r) = v (locate hk (rootHandle r q ok hk)) := by
  rw [fromRoot,one_run,address_exact]
  exact f.run (locate hk (rootHandle r q ok hk))

def fromProof (p : PR 1) : PR 1 := one p supportRoot

theorem support_run (p : PR 1) (t : Pf) :
    unary (fromProof p) (proof t) = unary p (root (source01 (Z3Source.Support.level t) t)) := by
  rw [fromProof,one_run,exactSupportRoot]
  rfl

theorem width (p : Pf) : 1 < (source01 (Z3Source.Support.level p) p).context.length := by
  simpa [source01,Ctx.empty] using many_sorts p

def atImage : Calc key (fun n => Number.image n.hk n.owner) :=
  args2 5 compile.out (Rep.storeAt (f:=Occurrence.frame) target)

def seated : Rep key (fun n => seatAll n.frame n.output) :=
  Rep.seated (f:=Occurrence.frame) target compile

def admission : Rep root (fun r => infer r.context r.original) :=
  contextAt.Z3Source_infer proofAt

/-- Totalize a numerical loader with the same default as Inline.prepare. -/
def checkedProof (p : PR 1) : PR 1 :=
  fromProof (chooseZero admission.out.pr (constant 0) p)

theorem checked_ok (p : PR 1) (t : Pf) (q : Seq) (h : uniformCheck t = some q) :
    unary (checkedProof p) (proof t) = unary p (root (source01 (Z3Source.Support.level t) t)) := by
  rw [checkedProof,support_run,Aperture.Code.zeroEq,admission.out.run]
  change (if code (uniformCheck t) = 0 then _ else _) = _
  rw [h,ite_eq_right (show code (some q) ≠ 0 from Nat.succ_ne_zero _)]

theorem checked_none (p : PR 1) (t : Pf) (h : uniformCheck t = none) :
    unary (checkedProof p) (proof t) = 0 := by
  rw [checkedProof,support_run,Aperture.Code.zeroEq,admission.out.run]
  change (if code (uniformCheck t) = 0 then _ else _) = _
  rw [h,ite_eq_left (show code (none : Option Seq) = 0 from rfl)]
  simp only [clock_code]

end StockSponsor.Static

namespace StockSponsor.Number
open Aperture.Bridge (PR test)
open Aperture.Code (unary one)
open Aperture.Tier.RigidLazyCompiler.SourceCodes (proof root)
open Z3Source (Pf Seq infer)
open StockTheoryLeafEnvelope (Root)
open StockLazyShellLocal (rootHandle Handle)
open StockIndexedUnifiedBadTotal (source01)
open Static (fromRoot checkedProof width atImage root_run checked_ok checked_none)

/-- Open initial plan and its complete seat environment for any original root. -/
def rootImagePR : PR 1 := fromRoot atImage.pr

theorem rootImage_exact (r : Root) (hk : 1 < r.context.length)
    (q : Seq) (ok : infer r.context r.original = some q) :
    unary rootImagePR (root r) = image hk (rootHandle r q ok hk) :=
  root_run atImage r hk q ok

/-- Uniform through Zω. This uses only the existing bare proof code. -/
def imagePR : PR 1 := checkedProof rootImagePR

def closedPR : PR 1 := one loadPR imagePR

theorem image_exact (p : Pf) (q : Seq) (ok : uniformCheck p = some q) :
    unary imagePR (proof p) =
      image (width p) (rootHandle (source01 (Z3Source.Support.level p) p) q ok (width p)) := by
  rw [imagePR,checked_ok _ p q ok,rootImage_exact _ (width p) q ok]

theorem image_none (p : Pf) (h : uniformCheck p = none) :
    unary imagePR (proof p) = 0 := checked_none _ p h

theorem closed_exact (p : Pf) (q : Seq) (ok : uniformCheck p = some q) :
    unary closedPR (proof p) =
      bill (launch (width p) (rootHandle (source01 (Z3Source.Support.level p) p) q ok (width p))) := by
  rw [closedPR,Static.one_run,image_exact p q ok,load_exact]

#print axioms rootImage_exact
#print axioms image_exact
#print axioms image_none
#print axioms closed_exact

end StockSponsor.Number
