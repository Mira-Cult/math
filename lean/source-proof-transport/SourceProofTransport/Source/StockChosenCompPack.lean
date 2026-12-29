import SourceProofTransport.Source.StockAllTheoryReadyUnified

set_option warningAsError true

namespace StockChosenCompPack
open Z3Source RichGentzen RichGentzen.Signed
open StockTheoryLeafEnvelope (Root Sealed Request)
open StockCompSourceEntrance StockCompGoodRosters StockCompCanonicalDirect

section Nat
open StockCompNatRender StockCompNatSchedule
theorem natPacked {R : Root} {path : Site} (s : Sealed R path) (a : Fm) (rule : s.request.rule = .comp .nat a) :
    ∃ good, let t := StockCompLiteralJoin.pack s.request .nat a good
      t.audit s.request.context.length s.request.target = true ∧
      StockCompCanonicalDirect.kit s.request = some ⟨s.request,StockLogicalBase.embed t⟩ := by
  let r := s.request
  have h := original s .nat a rule
  obtain ⟨p,p0,L⟩ := StockCompNatPlan.localMaterial h false
  obtain ⟨q,p1,Q⟩ := StockCompNatPlan.localMaterial h true
  obtain ⟨g0,G0⟩ := StockCompNatNeed.rank0 h false
  obtain ⟨g1,G1⟩ := StockCompNatNeed.rank0 h true
  let t := output r a g0 p0 g1 p1
  have good := StockCompLiteralJoin.goodCheck h (Bool.and_eq_true_iff.mp G0.checked).2 (checkedCov L.2.2)
    (Bool.and_eq_true_iff.mp G1.checked).2 (checkedCov Q.2.2)
  have check : t.audit r.context.length r.target = true := StockCompLiteralJoin.packAudit h good
  have B := StockCompNatPreflight.prepareEq h rule L Q
  have run := renderEq h L Q G0 G1 check
  refine ⟨StockCompLiteralJoin.good r .nat a g0 (covTree r a p0) g1 (covTree r a p1),check,?_⟩
  change kit r = some ⟨r,StockLogicalBase.embed t⟩
  unfold kit
  rw [B]
  simp only [bind,Option.bind,run]
  rfl
end Nat

section Set
open StockCompSetPrepared StockCompSetPlan StockCompSetSchedule StockCompSetRender
open StockCompSetHistorical StockTermBucketsTotal
open StockTermRelationBuckets (Exterior)
theorem setPacked {R : Root} {path : Site} (s : Sealed R path) (t : SortTy) (a : Fm)
    (rule : s.request.rule = .comp (.set t) a) :
    ∃ good, let out := StockCompLiteralJoin.pack s.request (.set t) a good
      out.audit s.request.context.length s.request.target = true ∧
      StockCompCanonicalDirect.kit s.request = some ⟨s.request,StockLogicalBase.embed out⟩ := by
  let r := s.request
  have h := original s (.set t) a rule
  have hk : 1 < r.context.length := by have e := h.level; change t.level+2 < r.context.length at e; omega
  obtain ⟨p,rs,L,P,W,E⟩ := localPrep s h false
  obtain ⟨q,ss,M,Q,V,F⟩ := localPrep s h true
  have inputs : Inputs r.context.length
      [extG r t a false,extC r t a false p,extG r t a true,extC r t a true q]
      [[need r t a false],rs,[need r t a true],ss] :=
    covers h false (.next (Nat.le_refl _) W P E
      (covers h true (.next (Nat.le_refl _) V Q F .nil)))
  obtain ⟨ys,batch',out⟩ := batch hk inputs
  cases out with
  | @next _ g0 _ _ ag0 out =>
    cases out with
    | @next _ p0 _ _ ap0 out =>
      cases out with
      | @next _ g1 _ _ ag1 out =>
        cases out with
        | @next _ p1 _ _ ap1 out =>
          cases out
          have B := StockCompSetPlan.prepareEq h rule L M
          have run := renderEq h (by rw [extEq]; exact batch') ag0 ap0 ag1 ap1
          have checked := StockCompLiteralJoin.packAudit h (StockCompLiteralJoin.goodCheck h
            (Bool.and_eq_true_iff.mp ag0).2 (Bool.and_eq_true_iff.mp ap0).2
            (Bool.and_eq_true_iff.mp ag1).2 (Bool.and_eq_true_iff.mp ap1).2)
          refine ⟨StockCompLiteralJoin.good r (.set t) a g0 p0 g1 p1,checked,?_⟩
          change kit r = _
          unfold kit
          rw [B]
          change (render (blueprint r t a p q)).bind _ = _
          rw [run]
          rfl



end Set

/-- Exposes exact preexisting pack shape, not another provider policy.
The Good and Spec child trees are separate in the retained literal. -/
theorem selected {R : Root} {path : Site} (s : Sealed R path) (j : SortTy) (a : Fm)
    (rule : s.request.rule = .comp j a) :
    ∃ left, let tree := StockCompLiteralJoin.pack s.request j a left
      tree.audit s.request.context.length s.request.target = true ∧
      StockTheoryLeafEnvelope.construct s StockAllTheoryReadyUnified.policy =
        some ⟨s.request,StockLogicalBase.embed tree⟩ := by
  have h : ∃ left, let tree := StockCompLiteralJoin.pack s.request j a left
      tree.audit s.request.context.length s.request.target = true ∧
      StockCompCanonicalDirect.kit s.request = some ⟨s.request,StockLogicalBase.embed tree⟩ := by
    cases j with
    | nat => exact natPacked s a rule
    | set t => exact setPacked s t a rule
  obtain ⟨left,good,picked⟩ := h
  refine ⟨left,good,?_⟩
  have policy : StockAllTheoryReadyUnified.policy s.request = some
      ⟨s.request,StockLogicalBase.embed (StockCompLiteralJoin.pack s.request j a left)⟩ := by
    unfold StockAllTheoryReadyUnified.policy StockAllTheoryDirect.knownTheory
    rw [rule]
    exact picked
  simp [StockTheoryLeafEnvelope.construct,policy,StockTheoryLeafEnvelope.accept,StockPreparedReady.embedAudit good]

#print axioms selected
end StockChosenCompPack

