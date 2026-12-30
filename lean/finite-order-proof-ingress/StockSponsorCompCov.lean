import StockSponsorCompPlan
/-!
**Search terms** · authentic comprehension covariance | sealed cross slot 11 |
reversed term matrix | historical arithmetic subdispatch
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
open StockCompNatDirections (shiftedRecipe oldExact)
open StockCompGoodRosters (inherited)
open StockNatChangeIngress (shifted)

-- Unfold the private definitions of the existing provider, as in
-- StockCompNatDirections. These are precision references, not replicas.
open Lean in
local macro "compImpl(" t:ident ")" : term =>
  StockCompCanonicalDirect.internalIdent t.getId

open Lean in
local macro "compUnfold" t:ident " at " h:ident : tactic => do
  let id ← StockCompCanonicalDirect.internalIdent t.getId
  `(tactic| unfold $id:ident at $h:ident)


theorem set_eq {s : Sealed R path} {t : SortTy} {a : Fm} {v : Bool}
    {p : StockSetMatrixCov.Plan} (h : StockCompSetPlan.Local s.request t a v p) :
    Relate.render (Relate.solve false) p = higher s.request t a v := by
  unfold StockCompSetPlan.Local at h
  compUnfold covDirection at h
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,started,_,made,eq⟩ := h
  cases eq
  have own := fromSet (roster s) started
  cases v
  · exact own.build_eq made
  · exact own.swap.build_eq made

theorem nat_eq {s : Sealed R path} {a : Fm} {v : Bool}
    {p : StockNatMatrixCov.Plan} {out : Tree} (h : Original s.request .nat a)
    (work : StockCompNatPlan.Local s.request a v p out) : out = nat s.request a v := by
  let r := s.request
  let X := x r .nat a
  let Y := y r .nat a
  let C0 := Hi r .nat a v
  let C' := observed r a v
  obtain ⟨_,tailEq⟩ := inherited r .nat a v
  have old := oldExact h.ports.table tailEq
  have pr : (fun i => do
      let q ← (shifted r).find? (fun g => decide (g.sort = SortTy.nat ∧ g.index = i+1))
      return selfCell q.tag q.fromTail) = cellRecipe r := funext (shiftedRecipe r)
  have start := work.1
  compUnfold natDirection at start
  change (if !(StockSealedRelationTermSelf.atPort C0 11 (pos (E.equality .nat X Y))) then none else _) =
    some _ at start
  split at start
  · contradiction
  change (compImpl(oldNat) r C0).bind _ = some _ at start
  rw [old] at start
  change (((List.range (r.context.depth .nat)).mapM
    (fun i => do
      let q ← (shifted r).find? (fun (g : GuardCell) => decide (g.sort = SortTy.nat ∧ g.index = i+1))
      return selfCell q.tag q.fromTail))).bind _ = some _ at start
  rw [pr] at start
  obtain ⟨cells,sel,run⟩ := Option.bind_eq_some_iff.mp start
  let H := StockNatChangeIngress.moved r X Y C' cells
  change (StockNatMatrixCov.prepare (if v then H.rev else H) a C' 7 4).bind _ = some _ at run
  obtain ⟨_,prep,eq⟩ := Option.bind_eq_some_iff.mp run
  cases eq
  have own := Matrix.moved (roster s) sel X Y C'
  cases v
  · exact own.solve_eq prep work.2.1
  · exact own.swap.solve_eq prep work.2.1

end Comprehension

#print axioms Comprehension.set_eq
#print axioms Comprehension.nat_eq
end StockSponsor.Static
