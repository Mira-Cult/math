import StockSponsorOriginalSeats
import StockSponsorProviderRooted

/-! Whole root launch image, factored over the exact occurrence backend.
The only numerical input at launch is the canonical authored Root word.
The plan branch and the exact ordered historical seat store use one
inferred original occurrence, without any executed path or receipt. -/
set_option autoImplicit false
set_option warningAsError true
namespace StockSponsorOriginalImageBase
open Aperture.Bridge (PR test)
open Aperture.Code (unary one pair runOne runPair pred inc chooseZero runChoose runInc runPred)
open StockSponsor.Static
open StockSponsor.Static.Occurrence
open StockSponsorOriginalSeats (occurrenceSeats)
open StockTheoryLeafEnvelope (Root)
open StockLazyShellLocal (rootHandle Handle)
open StockIndexedCutTree (Frame)
open Z3Source (infer Seq)
open Aperture.Tier.RigidLazyCompiler
open StockIndexedSourcePRBounds (packVec)
open StockIndexedUnifiedPRArithmetic (field fieldRun inspectWord inspectVec)
open StockIndexedUnifiedPRPaintThin (node2 node2Exact constant constantExact)
open StockIndexedUnifiedPRScaffold (vec)
open StockIndexedUnifiedPRRawRoles (lenPR lenExact)
open StockIndexedSourcePRInferRoot (wholeInfer inferExact)
open StockSponsorProviderRooted (addressPR exactAddress)

def rootAddress : PR 1 := pair (field (.proj 0) 1) (pair (field (.proj 0) 0) .zero)

theorem rootFields (R : Root) :
    inspectWord (SourceCodes.root R) 0 = code R.context ∧
      inspectWord (SourceCodes.root R) 1 = code R.original := by
  constructor
  · rw [ns_eq]
    simp [SourceCodes.root,packVec,inspectVec]
  · change inspectWord (SourceCodes.root R) 1 = SourceCodes.proof R.original
    simp [SourceCodes.root,packVec,inspectVec]

theorem address_exact (R : Root) :
    unary rootAddress (SourceCodes.root R) = code (R.original,R.context,([] : Scope)) := by
  unfold unary rootAddress
  rw [runPair,runPair,fieldRun,fieldRun]
  change Aperture.Batch.encode (inspectWord (SourceCodes.root R) 1)
    (Aperture.Batch.encode (inspectWord (SourceCodes.root R) 0) 0) = _
  rw [(rootFields R).1,(rootFields R).2]
  rfl

def authoredAt (backend : PR 1) : PR 2 :=
  let a := Aperture.Code.two addressPR (.proj 0) (.proj 1)
  chooseZero a .zero (inc (one backend (one pred a)))

theorem at_exact (backend : PR 1) (sound : ∀ n : Occurrence, unary backend n.key = n.written)
    {R : Root} {k : Nat} {F : Frame} (hk : 1 < k) (h : Handle R k F) :
    test (authoredAt backend) (SourceCodes.root R) (vec h.source.path) =
      (locate hk h).written+1 := by
  unfold test authoredAt
  simp only [runChoose,Aperture.Code.runTwo,runOne,runInc,runPred,PR.eval]
  change (if test addressPR (SourceCodes.root R) (vec h.source.path) = 0 then 0 else
    unary backend (test addressPR (SourceCodes.root R) (vec h.source.path)-1)+1) = _
  rw [exactAddress hk h,ite_eq_right (Nat.succ_ne_zero _),Nat.add_sub_cancel]
  exact congrArg (fun n => n+1) (sound (locate hk h))

def authoredRoot (backend : PR 1) : PR 1 := one backend rootAddress

theorem plan_exact (backend : PR 1) (sound : ∀ n : Occurrence, unary backend n.key = n.written)
    (R : Root) (q : Seq) (ok : infer R.context R.original = some q) (hk : 1 < R.context.length) :
    unary (authoredRoot backend) (SourceCodes.root R) =
      (locate hk (rootHandle R q ok hk)).written := by
  unfold authoredRoot unary
  rw [runOne]
  change unary backend (unary rootAddress (SourceCodes.root R)) = _
  rw [address_exact]
  exact sound (locate hk (rootHandle R q ok hk))

def image (backend : PR 1) : PR 1 :=
  node2 5 (authoredRoot backend) (one occurrenceSeats.pr rootAddress)

theorem image_exact (backend : PR 1) (sound : ∀ n : Occurrence, unary backend n.key = n.written)
    (R : Root) (q : Seq) (ok : infer R.context R.original = some q) (hk : 1 < R.context.length) :
    unary (image backend) (SourceCodes.root R) =
      StockSponsor.Number.image hk (rootHandle R q ok hk) := by
  change (node2 5 (authoredRoot backend) (one occurrenceSeats.pr rootAddress)).eval
    (Aperture.Bridge.cons (SourceCodes.root R) Fin.elim0) = _
  rw [node2Exact]
  change StockIndexedUnifiedPRScaffold.nodeCode 5
    [unary (authoredRoot backend) (SourceCodes.root R),
     unary (one occurrenceSeats.pr rootAddress) (SourceCodes.root R)] = _
  rw [plan_exact backend sound R q ok hk,unary,runOne]
  change StockIndexedUnifiedPRScaffold.nodeCode 5
    [(locate hk (rootHandle R q ok hk)).written,
     unary occurrenceSeats.pr (unary rootAddress (SourceCodes.root R))] = _
  rw [address_exact]
  rw [show unary occurrenceSeats.pr (code (R.original,R.context,([] : Scope))) =
      StockSponsor.Number.store (StockSponsor.seats
        (locate hk (rootHandle R q ok hk)).frame) from
      occurrenceSeats.run (locate hk (rootHandle R q ok hk))]
  rfl

#print axioms at_exact
#print axioms plan_exact
#print axioms image_exact
end StockSponsorOriginalImageBase
