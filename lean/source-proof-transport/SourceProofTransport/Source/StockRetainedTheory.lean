import SourceProofTransport.Source.StockUnifiedSourceReceipt

/-! Exact retained-source factorization for the original unified
provider. It removes recomputing the caller's source reservation,
not the later signed material audit, declaration of funds or checked
installed tree. The entry argument is an authentic Sealed source. -/
namespace StockRetainedTheory
open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal
open StockTheoryLeafEnvelope StockCompCanonicalDirect

open Lean in
local macro "compGoodCode" : term => do
  pure (← StockCompCanonicalDirect.internalIdent `goodCode)

private def prepareCore (q : StockTheoryLeafEnvelope.Request) : Option Blueprint := do
  let .comp s χ := q.rule | none
  let p ← q.ports.getLast?
  let k := q.context.length
  if !(decide (1 < k ∧ s.level+1 < k) && well k q.target) then none else
  let v := StockTheoryLeafEnvelope.nominal q.scope
  let a := form (enter v s) χ
  let a' := form (enter (enter v (.set s)) s) (χ.lift (.set s) 0)
  let g := E.guard s (.slot 0)
  let w := StockCanonicalSpec.witness s.level g a
  let G := E.guard (.set s) w
  let spec := StockCanonicalSpec.canonicalSpec s.level g a
  let shell := E.conj (E.guard (.set s) (.slot 0))
    (.all s.level (.arr g (.iff (.ap (.slot 1) (.slot 0)) a')))
  let θ := E.ex (s.level+1) shell
  if p.source ≠ .result ∨ p.coordinate ≠ .right 0 ∨ p.row ≠ neg θ ∨
    StockSealedRelationTermSelf.atPort q.target p.index (neg θ) = false ∨ E.plug w 0 shell ≠ .conj G spec then none else
  let U := E.all (s.level+1) (.neg shell)
  let W := E.plug w 0 shell
  let D := neg W :: pos (E.plug w 0 (.neg shell)) :: pos U :: q.target
  let gd ← compGoodCode q s χ a w (neg G::D)
  let cert := StockCanonicalSpec.buildCanonicalSpec s.level g a D
  let code := Code.notF U (.allT (s.level+1) (.neg shell) w
    (.notT W (.andF G spec gd (.literal cert))))
  return ⟨q,w,a,G,spec,code⟩

theorem originalReserve {R : Root} {p : Site} (s : Sealed R p) :
    reserve s.request.root s.request.sourcePath = some s.request := by
  obtain ⟨_,_,_,_,actual⟩ := StockTheorySourceView.ownView s
  rw [actual.originalRoot,actual.originalPath]
  exact s.issued

/-- All original callers are retained typed source requests; Eq/Comp/Ind
need not recreate the sealed proof from the whole Root. -/
def produce {R : Root} {p : Site} (s : Sealed R p) : Option Reply :=
  match s.request.rule with
  | .comp _ _ => do
    let code ← prepareCore s.request
    let t ← render code
    return ⟨s.request,StockLogicalBase.embed t⟩
  | .ind _ => do
    let t ← StockNatMatrixCov.serveInd s
    return ⟨s.request,StockLogicalBase.embed t⟩
  | .eqSubst .nat _ _ _ => StockNatEqSubstGeneric.make s
  | .eqSubst (.set _) _ _ _ => StockBucketTheoryKits.makeEq s
  | _ => StockAllTheoryReadyUnified.policy s.request

theorem compExact {R : Root} {p : Site} (s : Sealed R p) :
    prepareRequest s.request = prepareCore s.request := by
  unfold prepareRequest prepareCore
  simp only [originalReserve s,ne_eq,not_true_eq_false,ite_false]
  rfl

private theorem chosenRequest {R : Root} {p : Site} (s : Sealed R p) :
    ∃ t : Sealed s.request.root s.request.sourcePath,
      «seal» s.request.root s.request.sourcePath = some t ∧ t.request = s.request := by
  let t : Sealed s.request.root s.request.sourcePath := ⟨s.request,originalReserve s⟩
  exact ⟨t,StockUnifiedSourceReceipt.sealExact t,rfl⟩

private theorem indIgnoresIndex {R S : Root} {p q : Site} {s : Sealed R p}
    {t : Sealed S q} (h : t.request = s.request) :
    StockNatMatrixCov.serveInd t = StockNatMatrixCov.serveInd s := by
  unfold StockNatMatrixCov.serveInd
  rw [h]

private theorem natIgnoresIndex {R S : Root} {p q : Site} {s : Sealed R p}
    {t : Sealed S q} (h : t.request = s.request) :
    StockNatEqSubstGeneric.make t = StockNatEqSubstGeneric.make s := by
  simp only [StockNatEqSubstGeneric.make,accept,h]

private theorem setIgnoresIndex {R S : Root} {p q : Site} {s : Sealed R p}
    {t : Sealed S q} (h : t.request = s.request) :
    StockBucketTheoryKits.makeEq t = StockBucketTheoryKits.makeEq s := by
  simp only [StockBucketTheoryKits.makeEq,StockBucketTheoryKits.sealResult,
    accept,h,Option.bind_eq_bind]

theorem eqHistorical {R : Root} {p : Site} (s : Sealed R p) :
    produce s = StockAllTheoryReadyUnified.policy s.request := by
  obtain ⟨t,found,same⟩ := chosenRequest s
  cases tag : s.request.rule with
  | comp j a =>
    simp only [produce,StockAllTheoryReadyUnified.policy,StockAllTheoryDirect.knownTheory,
      tag,StockCompCanonicalDirect.kit,compExact s]
  | ind a =>
    simp only [produce,StockAllTheoryReadyUnified.policy,StockAllTheoryDirect.knownTheory,
      StockTheoryNatCovKits.knownTheory,StockTheoryNatCovKits.knownInd,tag,found,Option.bind_eq_bind]
    simp [same,indIgnoresIndex same]
  | eqSubst j a b f =>
    cases j with
    | nat =>
      simp only [produce,StockAllTheoryReadyUnified.policy,StockAllTheoryDirect.knownTheory,
        StockNatEqSubstGeneric.kit,tag,found,Option.bind_eq_bind]
      simp [same,natIgnoresIndex same]
    | set r =>
      simp only [produce,StockAllTheoryReadyUnified.policy,StockAllTheoryDirect.knownTheory,
        StockBucketTheoryKits.kit,tag,found,Option.bind_eq_bind]
      simp [same,setIgnoresIndex same]
  | eqRefl j u => simp only [produce,tag]
  | ext j => simp only [produce,tag]
  | pa a => simp only [produce,tag]

/-- The same independent accept operation. Request equality is especially
not replaced by printed data or an untrusted allegedly identical root ID. -/
def constructRetained {R : Root} {p : Site} (s : Sealed R p) : Option Reply := do
  let out ← produce s
  if accept s out then some out else none

theorem constructExact {R : Root} {p : Site} (s : Sealed R p) :
    constructRetained s = construct s StockAllTheoryReadyUnified.policy := by
  unfold constructRetained construct
  rw [eqHistorical s]

#print axioms originalReserve
#print axioms compExact
#print axioms eqHistorical
#print axioms constructExact

end StockRetainedTheory
