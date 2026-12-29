import SourceProofTransport.Source.StockIndAuthoredReady
import SourceProofTransport.Source.StockIndPairInitial
import SourceProofTransport.Source.StockNatCovOfFrame
import SourceProofTransport.Source.StockIndShellTyping
import SourceProofTransport.Source.StockIndOriginalStationary

/-! Original admitted Stock induction at every finite order ≥ 2.
No prepared material, scope assumption beyond source admission, or
old runtime grant is supplied by the caller. -/
namespace StockIndAllSource
open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal
open StockTheoryLeafEnvelope (Root Sealed nominal)
open StockIndMatrixEnvelope StockIndPrepareTotal StockIndOuterShell StockIndInvShell
open StockIndLocalGeneric StockIndPreparedReady StockIndAuthoredReady StockPreparedReady
open StockIndPrepareRoster StockIndStationaryGeneral
open StockIndexedCutTree (Frame bracket)
open StockIndexedCutTree.Full

theorem sourceInfo {R : Root} {path : Site} (s : Sealed R path) (φ : Fm)
    (rule : s.request.rule = .ind φ) :
    let r := s.request
    r.originalSequent = ⟨[],[indFormula φ]⟩ ∧
    infer r.context (.ind φ) = some r.originalSequent ∧
    r.target = StockNominalShells.bracket (nominal r.scope) r.context r.originalSequent ∧
    φ.wf (r.context.push .nat) = true ∧
    neg (form (nominal r.scope) (indFormula φ)) ∈ r.target := by
  obtain ⟨N,q,_,I,C⟩ := StockTheorySourceView.ownView s
  have hh : N.proof = .ind φ := StockTheorySourceView.indOrigin (C.sourceRule.trans (congrArg some rule))
  have same : infer s.request.context (.ind φ) = some s.request.originalSequent := by
    rw [C.context,C.originalSequent,← hh]
    exact I
  have shape : s.request.originalSequent = ⟨[],[indFormula φ]⟩ ∧ φ.wf (s.request.context.push .nat) = true := by
    unfold infer at same
    split at same
    · rename_i step
      exact ⟨(Option.some.inj same).symm,(Bool.and_eq_true_iff.mp step).2⟩
    · contradiction
  exact ⟨shape.1,same,by rw [C.originalSequent]; exact C.roof,shape.2,by
    rw [C.roof,← C.originalSequent,shape.1]
    simp [StockNominalShells.bracket]⟩

theorem typedSides {r : StockTheoryLeafEnvelope.Request} {p : Prepared r}
    {a b : SiteHole} {C : Br} {A B : E} {out l rr f : Tree → Tree}
    (S : Local p a b C A B out l rr f) (wf : well r.context.length r.target = true) :
    well r.context.length a.work.roof = true ∧ well r.context.length b.work.roof = true := by
  have w := StockIndShellTyping.shell S.outerCheck (well_iff.mp wf)
  have exactPair : OK r.context.length [] (.conj A B) .fm := w _ S.principal
  obtain ⟨la,lb⟩ := StockPreparedNatPair.conjInv exactPair
  exact ⟨well_iff.mpr (StockIndShellTyping.shell S.leftCheck (StockShapeWell.consNeg w la)),
    well_iff.mpr (StockIndShellTyping.shell S.rightCheck (StockShapeWell.consNeg w lb))⟩

theorem actualWork {q : Cov} (ready : StockIndInitialGood.Initial q)
    (source : q.matrix.wf (q.owner.context.push .nat) = true)
    (wf : well q.owner.context.length q.roof = true) :
    Work q := by
  obtain ⟨H,e,g,ports⟩ := StockIndInitialGood.admissible ready
  exact ⟨ready.minimum,wf,H,e,StockNatCovOfFrame.cap q.matrix g wf source ports,ports⟩

theorem all {R : Root} {path : Site} (s : Sealed R path) (φ : Fm)
    (rule : s.request.rule = .ind φ) (hk : 1 < s.request.context.length) :
    let F := Lift.rootRowsFrom 0 s.request.target
    let hRoof := Lift.rootRowsFrom_bracket 0 s.request.target
    ∃ p : Tree, p.audit s.request.context.length s.request.target = true ∧
      StockTheoryLeafEnvelope.construct s StockAllTheoryDirect.knownTheory =
        some ⟨s.request,StockLogicalBase.embed p⟩ ∧
      (prepareStart s StockAllTheoryDirect.knownTheory F hRoof).isSome = true := by
  let r := s.request
  let ν := nominal r.scope
  let P := form (enter ν .nat) φ
  let S := form (enter ν .nat) φ.substSucc
  let Z := form ν (φ.subst .nat 0 (.num .zero))
  obtain ⟨orig,proof,roof,body,head⟩ := sourceInfo s φ rule
  obtain ⟨w,yes',T,select,step⟩ := originalStationary r φ hk body
  have h' : neg (.arr Z (.arr (Step P S) (Goal P))) ∈ r.target := head
  have preparedEq : StockIndMatrixEnvelope.prepare r = some (blueprint r φ P S Z T) :=
    StockIndOriginalStationary.pinnedBlueprint r φ rule orig proof roof T select
  let p : Prepared r := ⟨blueprint r φ P S Z T,preparedEq⟩
  have L := localOfBlueprint r φ P S Z T p rfl hk w h' yes' step
  have wellRoot := StockSourceRoofWell.issued s hk
  obtain ⟨left,right⟩ := typedSides L wellRoot
  have a := StockIndAllSource.actualWork (StockIndPairInitial.pairReady s φ rule hk false) body left
  have b := StockIndAllSource.actualWork (StockIndPairInitial.pairReady s φ rule hk true) body right
  exact finishes s φ rule P S Z T p rfl hk w h' yes' step a b rfl rfl wellRoot _ _

namespace OneSortControl
def raw : Root := ⟨[0],.ind .bot⟩
theorem realSource : (StockTheoryLeafEnvelope.reserve raw []).isSome = true := by decide
def sealed : Sealed raw [] :=
  ⟨(StockTheoryLeafEnvelope.reserve raw []).get realSource,Option.eq_some_of_isSome realSource⟩
theorem guardedTargetNotTyped :
    well sealed.request.context.length sealed.request.target = false := by decide
end OneSortControl

end StockIndAllSource
