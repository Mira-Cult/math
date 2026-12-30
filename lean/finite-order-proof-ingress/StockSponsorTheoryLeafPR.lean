import StockSponsorProviderPR
import StockSponsorWitnessPR
import SourceProofTransport.Sponsor.StockSponsorMount

/-!
**Search terms** · theory leaf from original cursor | induction and comprehension PR |
exact authored Plan | sealed source projection | public source word

The representation of a position includes the current proof, context
and nominal list. It omits the header, all issued proof objects, source
paths, roles and certification data. Recovery is proved on each actual
position. Equal input words are never taken to imply equality of roles.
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

open Z3Source (PAAxiom)
open Aperture.Tier.RigidLazyCompiler.SourceCodes (proof ax)
open StockTheoryLeafEnvelope (Rule asRule)
open StockLazyUnifiedFront (originalLeafTotal exactTheoryHead)

open StockLazyShellLocal (Origin hdr)
open StockLazyUnifiedFront (Code Head originalHead revealHead)
open Z3Source (infer)


structure Occurrence where
  root : Root
  level : Nat
  frame : Frame
  hk : 1 < level
  owner : Handle root level frame

abbrev Address := Pf × Ctx × Scope

namespace Occurrence

def locate (hk : 1 < k) (h : Handle R k F) : Occurrence := ⟨R,k,F,hk,h⟩

def address (n : Occurrence) : Address :=
  let o := n.owner.source.cursor
  (o.proof,o.ctx,Scope.trace o.binders)

def key (n : Occurrence) := code n.address

def output (n : Occurrence) := write n.hk (.authored n.owner)

def header (n : Occurrence) := n.owner.source.header

def rowsAt (n : Occurrence) := rows n.frame

def written (n : Occurrence) := code n.output

def rank (n : Occurrence) := proof n.address.1

def inputWord : Rep key address := Rep.ofInput address

def height : Calc key rank := inputWord.first.out

def inferAt : Rep key header :=
  inputWord.second.first.checked inputWord.first (fun n => n.owner.source.checked)

theorem bracket (n : Occurrence) :
    Scope.roof n.address.2.2 n.address.2.1 n.header = n.rowsAt := by
  unfold rowsAt
  rw [n.owner.frame]
  simp only [hdr,Scope.roof,address,header,Scope.trace_eq]

def target : Rep key rowsAt :=
  (inputWord.second.second.Scope_roof inputWord.second.first inferAt).change bracket

end Occurrence

namespace Provider
open Occurrence

/-- A family of *test inputs* for the proof of agreement. Only
`key z.1` is visible to the primitive recursive term. -/
abbrev Issued := (n : Occurrence) × Leaf n.owner

def origin (z : Issued) := key z.1

def paper (z : Issued) := z.2.request

def requestAt : Rep origin paper := by
  apply Rep.request
  · refine (inputWord.second.second.via Sigma.fst (input _)).change ?_
    intro z
    rw [paper,z.2.owned.scope]
    rfl
  · refine (inputWord.second.first.via Sigma.fst (input _)).change ?_
    intro z
    exact z.2.owned.context.symm
  · exact (target.via Sigma.fst (input _)).change (fun z => z.2.exactRoof)

def ruleAt : Rep origin (fun z => (paper z).rule) :=
  ⟨(inputWord.first.via Sigma.fst (input _)).out.change (fun z => source_rule z.2.owned.sourceRule)⟩

def selectedTree : Rep origin (fun z => make (paper z) (paper z).rule) :=
  requestAt.Provider_make ruleAt

def word (z : Issued) := Plan.reserve (literal (material z.1.hk z.2))

def selectedPlan : Rep origin word := by
  refine (selectedTree.Static_fromTree (target.via Sigma.fst (input _))).Plan_reserve.change ?_
  intro z
  unfold word
  rw [material_literal z.1.hk z.2 _ (complete z.2.seal (z.2.exactHeight.symm ▸ z.1.hk))]
  rfl

def leafPR : PR 1 := selectedPlan.out.pr

/-- Uniform exactness with no supplied Leaf, success or material. -/
theorem leaf_exact (n : Occurrence) (kind : (asRule n.address.1).isSome = true) :
    unary leafPR n.key = n.written := by
  obtain ⟨l,e⟩ := originalLeafTotal n.owner kind
  change unary leafPR n.key = code (authored n.hk ⟨n.frame,n.owner⟩)
  rw [authored_eq]
  have h := exactTheoryHead n.hk n.owner kind l e
  change _ = code (head n.hk (write n.hk) (originalHead n.hk n.owner))
  rw [h]
  exact selectedPlan.out.run ⟨n,l⟩

end Provider

#print axioms Provider.leaf_exact
#print axioms Occurrence.inferAt
end StockSponsor.Static
