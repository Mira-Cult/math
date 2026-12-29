import SourceProofTransport.Source.StockTheorySourceView
import SourceProofTransport.Source.StockIndPrepareTotal
import SourceProofTransport.Source.StockExtExteriorShape

/-! The two variable-order source-preparation results start from an
actual Sealed antecedent. None requires an already completed Tree. -/
namespace StockPreparedTheorySource
open Z3Source RichGentzen RichGentzen.Signed StockTheoryLeafEnvelope

theorem reserveSame {R : Root} {path : Site} (s : Sealed R path) :
    reserve s.request.root s.request.sourcePath = some s.request := by
  obtain ⟨N,q,_,_,v⟩ := StockTheorySourceView.ownView s
  rw [v.originalRoot,v.originalPath]
  exact s.issued

theorem indSomePrepared {R : Root} {path : Site} (s : Sealed R path) (φ : Fm)
    (rule : s.request.rule = .ind φ) :
    ∃ p, StockIndMatrixEnvelope.prepare s.request = some p ∧ p.holes.length = 2 ∧
      p.holes.all (fun h => h.work.valid s.request.context.length) = true := by
  obtain ⟨N,q,_,inferQ,view⟩ := StockTheorySourceView.ownView s
  have owner : N.proof = .ind φ :=
    StockTheorySourceView.indOrigin (view.sourceRule.trans (congrArg some rule))
  have src : infer s.request.context (.ind φ) = some s.request.originalSequent := by
    rw [view.context,view.originalSequent,← owner]
    exact inferQ
  have sq : s.request.originalSequent = ⟨[],[indFormula φ]⟩ := by
    unfold infer at src
    split at src
    · exact (Option.some.inj src).symm
    · contradiction
  have roof : s.request.target =
    StockNominalShells.bracket (nominal s.request.scope) s.request.context s.request.originalSequent := by
    rw [view.originalSequent]
    exact view.roof
  exact StockIndPrepareTotal.somePrepared s.request φ rule sq src roof

theorem extSomePrepared {R : Root} {path : Site} (s : Sealed R path) (t : SortTy)
    (rule : s.request.rule = .ext t) :
    let r := s.request
    let q := StockExtPrepareOne.single t r.target
    StockBucketOrderedFill.Shape r.context.length r.context.length r.target
       (StockBucketTheoryKits.extPlan (nominal r.scope) t r.target) [q] ∧
    StockTermRelationBuckets.collect r.context.length r.target
       (StockBucketTheoryKits.extPlan (nominal r.scope) t r.target) = some [q] := by
  obtain ⟨N,q,_,inferQ,view⟩ := StockTheorySourceView.ownView s
  have owner : N.proof = .ext t :=
    StockTheorySourceView.extOrigin (view.sourceRule.trans (congrArg some rule))
  have src : infer s.request.context (.ext t) = some q := by
    rw [view.context,← owner]
    exact inferQ
  have srcInfo : (.set t : SortTy).level < s.request.context.length ∧ q = ⟨[],[extFormula t]⟩ := by
    unfold infer at src
    split at src
    · rename_i a
      exact ⟨of_decide_eq_true a,(Option.some.inj src).symm⟩
    · contradiction
  have selected : neg (form (nominal s.request.scope) (extFormula t)) ∈ s.request.target := by
    rw [view.roof,srcInfo.2]
    simp [StockNominalShells.bracket]
  exact ⟨StockExtExteriorShape.exterior _ t _ srcInfo.1 selected,
    StockExtExteriorShape.exactRoster _ t _ srcInfo.1 selected⟩

end StockPreparedTheorySource
