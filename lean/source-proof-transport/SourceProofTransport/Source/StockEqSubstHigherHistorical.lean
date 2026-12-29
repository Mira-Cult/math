import SourceProofTransport.Source.StockEqSubstHigherSource
import SourceProofTransport.Source.StockTermBucketsTotal
import SourceProofTransport.Source.StockAllTheoryDirect

/-! Original arbitrary higher EqSubst through the unchanged historical
provider, including its exact addressed roles and scheduled material. -/
namespace StockEqSubstHigherHistorical
open Z3Source RichGentzen RichGentzen.Signed
open StockTheoryLeafEnvelope

theorem originalSeal {R : Root} {path : Site} (s : Sealed R path) :
    «seal» s.request.root s.request.sourcePath = some
      (⟨s.request,StockPreparedTheorySource.reserveSame s⟩ : Sealed s.request.root s.request.sourcePath) := by
  have own := StockPreparedTheorySource.reserveSame s
  unfold «seal»
  split
  · rename_i mine
    have bad := mine.symm.trans own
    cases bad
  · rename_i q mine
    have match' := Option.some.inj (mine.symm.trans own)
    subst q
    rfl

theorem exactLiteral {R : Root} {path : Site} (s : Sealed R path) (t : SortTy)
    (x y : Tm) (a : Fm) (rule : s.request.rule = .eqSubst (.set t) x y a) :
    ∃ out, out.audit s.request.context.length s.request.target = true ∧
      StockAllTheoryDirect.knownTheory s.request = some ⟨s.request,StockLogicalBase.embed out⟩ := by
  let r := s.request
  have exact := StockEqSubstSourcePorts.source s (.set t) x y a rule
  have hk : 1 < r.context.length := by
    have room : t.level+1 < r.context.length := of_decide_eq_true exact.context
    omega
  let D : Sealed r.root r.sourcePath := ⟨r,StockPreparedTheorySource.reserveSame s⟩
  have DRule : D.request.rule = .eqSubst (.set t) x y a := rule
  obtain ⟨p,rs,_,prep,shape,each,_,_⟩ := StockEqSubstHigherSource.localScope D t x y a DRule hk
  have well' := StockSourceRoofWell.issued D hk
  obtain ⟨out,found,checked⟩ := StockTermBucketsTotal.oneRoot hk (Nat.le_refl _) shape well' each rfl
  have accept' : accept D ⟨r,StockLogicalBase.embed out⟩ = true := by
    change (decide (r = r) && (well r.context.length r.target &&
      (StockLogicalBase.embed out).check r.context.length r.target)) = true
    rw [StockLogicalBase.embed_check]
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true rfl,checked⟩
  refine ⟨out,checked,?_⟩
  unfold StockAllTheoryDirect.knownTheory
  rw [rule]
  change StockBucketTheoryKits.kit r = _
  unfold StockBucketTheoryKits.kit
  rw [originalSeal s]
  change (if r ≠ r then none else match r.rule with
    | .ext _ => StockBucketTheoryKits.makeExt D
    | .eqSubst (.set _) _ _ _ => StockBucketTheoryKits.makeEq D
    | _ => none) = _
  rw [ite_eq_right (by simp),rule,prep,found]
  change StockBucketTheoryKits.sealResult D out = _
  unfold StockBucketTheoryKits.sealResult
  change (if accept D ⟨r,StockLogicalBase.embed out⟩ then some _ else none) = _
  rw [accept']
  rfl

end StockEqSubstHigherHistorical
