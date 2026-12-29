import SourceProofTransport.Source.StockExtUniformRecursive
import SourceProofTransport.Source.StockPreparedReady

/-! A separate exact source-facing recursive provider. This is not a
claim about the existing bucket policy or the old event trace. -/
namespace StockExtUniformReady
open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal
open StockTheoryLeafEnvelope StockPreparedReady
open StockIndexedCutTree (Frame bracket)
open StockIndexedCutTree.Full

def provider (r : Request) : Option Reply :=
  match r.rule with
  | .ext t => do
    let k := r.context.length
    let code := StockBucketTheoryKits.extPlan (nominal r.scope) t r.target
    let p ← StockSealedRelationTermSelf.fill (StockSealedRelationTermSelf.solve k) r.target code
    if p.audit k r.target then some ⟨r,StockLogicalBase.embed p⟩ else none
  | _ => none

theorem original {R : Root} {path : Site} (s : Sealed R path) (t : SortTy)
    (rule : s.request.rule = .ext t) (wf : well s.request.context.length s.request.target = true)
    (F : Frame) (roof : bracket F = s.request.target) :
    ∃ p : Tree, p.audit s.request.context.length s.request.target = true ∧
      construct s provider = some ⟨s.request,StockLogicalBase.embed p⟩ ∧
      (prepareStart s provider F roof).isSome = true := by
  obtain ⟨p,run,aud⟩ := StockExtUniformRecursive.original s t rule wf
  have get : provider s.request = some ⟨s.request,StockLogicalBase.embed p⟩ := by
    change StockSealedRelationTermSelf.fill
      (StockSealedRelationTermSelf.solve s.request.context.length) s.request.target
      (StockBucketTheoryKits.extPlan (nominal s.request.scope) t s.request.target) = some p at run
    simp [provider,rule,run,aud,bind,Option.bind]
  have embed := embedAudit aud
  have ready : construct s provider = some ⟨s.request,StockLogicalBase.embed p⟩ := by
    simp [construct,get,accept,embed]
  exact ⟨p,aud,ready,by rw [prepareStartIff,ready]; rfl⟩

namespace ClassDomain
def source : Root := ⟨Ctx.empty 4,.ext .cls⟩
theorem issued : (reserve source []).isSome = true := by decide
def sealed : Sealed source [] := ⟨(reserve source []).get issued,Option.eq_some_of_isSome issued⟩
def frame : Frame := Lift.rootRowsFrom 0 sealed.request.target
theorem roof : bracket frame = sealed.request.target := Lift.rootRowsFrom_bracket 0 _
theorem wellRoot : well sealed.request.context.length sealed.request.target = true := by decide
theorem originalClass :
    ∃ p, p.audit sealed.request.context.length sealed.request.target = true ∧
      construct sealed provider = some ⟨sealed.request,StockLogicalBase.embed p⟩ ∧
      (prepareStart sealed provider frame roof).isSome = true :=
  original sealed .cls rfl wellRoot frame roof
end ClassDomain

end StockExtUniformReady
