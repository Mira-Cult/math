import StockRetainedSuccNeQuote

/-! All six genuine retained PA leaves with exact selected installed
material and tag-side count. The code-field quote for SuccNeZero does
not automatically apply to the other five richer typed templates. -/
namespace StockRetainedPAQuote
open Z3Source RichGentzen RichGentzen.Signed
open StockTheoryLeafEnvelope StockNumberProfileCore

def tagUnits (r : Request) : Option Nat :=
  match r.rule with
  | .pa a => some (StockPAProfileQuote.quote a)
  | _ => none

theorem selected {R : Root} {path : Site} (s : Sealed R path) (a : PAAxiom)
    (tag : s.request.rule = .pa a) :
    let t := StockPALeavesSymbolicSix.kit s.request.target a
    StockRetainedTheory.produce s = some ⟨s.request,StockLogicalBase.embed t⟩ ∧
      tagUnits s.request = some (cost t) := by
  dsimp only
  refine ⟨?_,?_⟩
  · simp [StockRetainedTheory.eqHistorical,StockAllTheoryReadyUnified.policy,StockAllTheoryDirect.knownTheory,
      StockTheoryNatCovKits.knownTheory,StockTheoryRelationAdapters.theory,StockTheoryLeafInitial.initial,tag]
  · simp only [tagUnits,tag,StockPAProfileQuote.exact]

theorem selectedAccepted {R : Root} {path : Site} (s : Sealed R path) (a : PAAxiom)
    (hk : 1 < s.request.context.length) (tag : s.request.rule = .pa a) :
    let t := StockPALeavesSymbolicSix.kit s.request.target a
    StockRetainedTheory.constructRetained s = some ⟨s.request,StockLogicalBase.embed t⟩ ∧
      tagUnits s.request = some (cost t) ∧ t.audit s.request.context.length s.request.target = true := by
  let t := StockPALeavesSymbolicSix.kit s.request.target a
  obtain ⟨found,q⟩ := selected s a tag
  have raw := (StockRetainedTheory.eqHistorical s).symm.trans found
  obtain ⟨z,checked,e,accepted⟩ := StockUnifiedSourceReceipt.returned s hk
  have literal : StockLogicalBase.embed z = StockLogicalBase.embed t :=
    congrArg Reply.proof (Option.some.inj (e.symm.trans raw))
  have exactAudited : t.audit s.request.context.length s.request.target = true := by
    have verified := StockPreparedReady.embedAudit checked
    rw [literal] at verified
    change (well s.request.context.length s.request.target &&
      (StockLogicalBase.embed t).check s.request.context.length s.request.target) = true at verified
    rw [StockLogicalBase.embed_check] at verified
    exact verified
  change StockRetainedTheory.constructRetained s = some ⟨s.request,StockLogicalBase.embed t⟩ ∧
      tagUnits s.request = some (cost t) ∧ t.audit s.request.context.length s.request.target = true
  refine ⟨?_,q,exactAudited⟩
  rw [StockRetainedTheory.constructExact,accepted,literal]

#print axioms selected
#print axioms selectedAccepted
end StockRetainedPAQuote
