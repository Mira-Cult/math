import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyClosedConfig
import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyNamedSource
import OrdinalAnalysisAdaptersBuchholzPi11Proof436.HistoryConfigReady
import OrdinalAnalysisAdaptersBuchholzPi11Proof436.HistoryCompressedReady
import OrdinalAnalysisAdaptersBuchholzPi11Proof436.HistoryTopReady
import OrdinalAnalysisAdaptersBuchholzPi11Proof436.LiteralReadyTopProgress
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open ParameterFreeReaders Aperture.Bridge Aperture.KB Numeric
open _root_.ParameterFreeReaders.Buchholz.ID.ND (accessibilityOperatorAt reachOK constantConfigClosure constantCompressedProof historyTopFromReach compressedHistoryOperator)
theorem readyVirtualNamedHistory (p : PR 3) {D : List NamedTy} {t : ParameterFreeReaders.Term} {A : NamedTy}
    (bank : Acyclic D) (h : PositiveTyped D [] t A)
    (alias : ∀ n C, D[n]?=some C → Nonempty {d : AliasWitnessProof (virtualAnalyticBank bank p t) (runtimeTruth (augmentedHistoryPR p t) p) (codedRuntimeSymbols 2) (analyticNames D.length) n C // d.ready (augmentedHistoryPR p t) p}) :
    Nonempty {d : StandardProof (virtualCompressedBank bank p t) (runtimeTruth (augmentedHistoryPR p t) p) [.row 0 (.num 0) true] // PRAReady (augmentedHistoryPR p t) p d} := by
  let B:=virtualAnalyticBank bank p t
  let H:=augmentedHistoryPR p t
  have hLen : B.operators.length=3+D.length:=virtualAnalyticLength bank p t
  have hHist : B.operator 0=accessibilityOperatorAt 0 0:=by
    rw [virtualAnalyticOperator bank p t 0 (by decide)]
    exact analyticBankOld bank 0 (by decide)
  have hNum : B.operator 1=accessibilityOperatorAt 1 ltSymbol:=by
    rw [virtualAnalyticOperator bank p t 1 (by decide)]
    exact analyticBankOld bank 1 (by decide)
  have hC : B.operator 2=reachOK p t:=virtualAnalyticConstant bank p t
  have hi : 2<B.operators.length := by omega
  have h0 : 0<B.operators.length := by omega
  let closure : ConfigClosureRule B (runtimeTruth H p) 2 stepSymbol :=
    ConfigClosureRule.fromProof (constantConfigClosure (runtimeParity H p) p t (truthHistory H p)
      ltSymbol eqSymbol stepSymbol (truthLt H p) (truthEq H p) (truthStep H p) hHist h0 hC hi)
  have hc : ClosureReady H p 2 closure := by
    intro Γ u d hd
    unfold closure ConfigClosureRule.fromProof
    apply PRAReady.cut
    · exact PRAReady.weaken _ _ hd
    · apply PRAReady.weaken
      exact PRAReady.constantConfigClosure (runtimeParity H p) p t (truthHistory H p)
        (truthLt H p) (truthEq H p) (truthStep H p) hHist h0 hC hi u
  let aliases := fun n C he=>(Classical.choice (alias n C he)).val
  have ha : ∀ n C he,(aliases n C he).ready H p := fun n C he=>(Classical.choice (alias n C he)).property
  obtain ⟨⟨d,hd⟩⟩ := namedSourceReady H p 2 closure hi hc bank (analyticNames D.length)
    (analyticNamesClosed D.length) aliases ha h (by simp)
  let c : StandardProof B (runtimeTruth H p) [.row 2 (.num (configCode (.eval t [] .done))) true] :=
    Closure.FixedWitnessedSource.config H p 2 closure hi (analyticNames D.length) (fun _=>truePred) d.fixed
  have hrc : PRAReady H p c := by
    apply Closure.FixedWitnessedSource.config_ready
    · exact hc
    · intro ρ e k W
      apply SourceWith.fixed_ready; exact hd
  let q := constantCompressedProof B p t ltSymbol eqSymbol (truthLt H p) (truthEq H p)
    (by omega) hHist hNum hC c
  have hq : PRAReady H p q := by
    apply PRAReady.constantCompressedProof; exact hrc
  change StandardProof (virtualCompressedBank bank p t) (runtimeTruth H p)
    [(reachOK p t).at (.num (configCode (.eval t [] .done)))] at q
  have hr : 0<(virtualCompressedBank bank p t).operators.length := by rw [virtualCompressedLength];omega
  let r := historyTopFromReach (runtimeParity H p) p t (truthHistory H p)
    ltSymbol eqSymbol (truthLt H p) (truthEq H p) (compressedHistoryOperator _ _ _ _) hr q
  refine ⟨⟨r,?_⟩⟩
  apply PRAReady.historyTopFromReach; exact hq
theorem readyNamedHistoryWO (p : PR 3) {D : List NamedTy} {t : ParameterFreeReaders.Term} {A : NamedTy}
    (bank : Acyclic D) (h : PositiveTyped D [] t A)
    (alias : ∀ n C, D[n]?=some C → Nonempty {d : AliasWitnessProof (virtualAnalyticBank bank p t) (runtimeTruth (augmentedHistoryPR p t) p) (codedRuntimeSymbols 2) (analyticNames D.length) n C // d.ready (augmentedHistoryPR p t) p}) :
    L2Logic.Pi11CA0.Derives (originalHistoryWOFormula p t) := by
  obtain ⟨⟨d,hd⟩⟩ := readyVirtualNamedHistory p bank h alias
  exact originalHistoryWOOfReadyTop p bank d hd
#print axioms readyNamedHistoryWO
end ParameterFreeReaders.Buchholz.ID.Candidates
