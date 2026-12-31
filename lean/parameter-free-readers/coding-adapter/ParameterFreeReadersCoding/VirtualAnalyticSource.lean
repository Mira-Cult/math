import ParameterFreeReadersCoding.VirtualReaderClosureWitnesses
import ParameterFreeReadersCoding.VirtualAnalyticBank
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open ParameterFreeReaders Aperture.Bridge Aperture.KB Numeric
open _root_.ParameterFreeReaders.Buchholz.ID.ND (accessibilityOperatorAt reachOK constantConfigClosure
  constantCompressedProof historyTopFromReach compressedHistoryOperator)

noncomputable def virtualNamedConfig (p : PR 3) {D : List NamedTy} {t : ParameterFreeReaders.Term} {A : NamedTy}
    (bank : Acyclic D) (h : PositiveTyped D [] t A) :
    StandardProof (virtualAnalyticBank bank p t) (runtimeTruth (augmentedHistoryPR p t) p)
      [.row 2 (.num (configCode (.eval t [] .done))) true] := by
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
  let closure : ConfigClosureRule B (runtimeTruth H p) 2 stepSymbol :=
    ConfigClosureRule.fromProof (constantConfigClosure (runtimeParity H p) p t (truthHistory H p)
      ltSymbol eqSymbol stepSymbol (truthLt H p) (truthEq H p) (truthStep H p)
      hHist (by omega) hC (by omega))
  apply Closure.namedConfig H p 2 closure (by omega) bank (analyticNames D.length)
    (analyticNamesClosed D.length) _ h (fun _=>truePred)
  intro n C he
  have hc:=acyclicLookup bank he
  have hn:=List.getElem?_eq_some_iff.mp he |>.1
  have hA : B.operator (3+n)=analyticAliasOperator D.length n C:=by
    rw [virtualAnalyticOperator bank p t _ (by omega)]
    exact analyticBankNew bank n C he
  exact analyticAliasProof H p D.length n C hc.1 hc.2.1 hn hc.2.2 hA
    (by omega) hNum (by omega)

/-- Every original accepted named reader has its actual literal
ordinary source history proof in a bank of exactly s+1 rows. No
syntactic support or proof-choice hypothesis is needed. -/
noncomputable def virtualNamedHistory (p : PR 3) {D : List NamedTy} {t : ParameterFreeReaders.Term}
    {A : NamedTy} (bank : Acyclic D) (h : PositiveTyped D [] t A) :
    StandardProof (virtualCompressedBank bank p t) (runtimeTruth (augmentedHistoryPR p t) p)
      [.row 0 (.num 0) true] := by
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
  have d:=constantCompressedProof B p t ltSymbol eqSymbol (truthLt H p) (truthEq H p)
    (by omega) hHist hNum hC (virtualNamedConfig p bank h)
  change StandardProof (virtualCompressedBank bank p t) (runtimeTruth H p)
    [(reachOK p t).at (.num (configCode (.eval t [] .done)))] at d
  exact historyTopFromReach (runtimeParity H p) p t (truthHistory H p)
    ltSymbol eqSymbol (truthLt H p) (truthEq H p) (compressedHistoryOperator _ _ _ _)
    (by rw [virtualCompressedLength];omega) d

noncomputable def virtualNamedLabel (p : PR 3) {D : List NamedTy} {t : ParameterFreeReaders.Term}
    {A : NamedTy} (bank : Acyclic D) (h : PositiveTyped D [] t A)
    (xs : List Nat) (hx : History.Legal (LabelStep (dispatch p)) (.eval t [] .done) xs) : Buchholz.Term :=
  readerConventionalLabel p t (virtualCompressedBank bank p t) (virtualCompressedScoped bank p t)
    _ 0 (truthHistory _ _) (compressedHistoryOperator _ _ _ _) (virtualNamedHistory p bank h) xs hx

theorem virtualNamedLabelStrict (p : PR 3) {D : List NamedTy} {t : ParameterFreeReaders.Term}
    {A : NamedTy} (bank : Acyclic D) (h : PositiveTyped D [] t A)
    (xs : List Nat) (n : Nat) (hx : History.Legal (LabelStep (dispatch p)) (.eval t [] .done) xs)
    (hy : History.Legal (LabelStep (dispatch p)) (.eval t [] .done) (xs++[n])) :
    Buchholz.LT (virtualNamedLabel p bank h (xs++[n]) hy) (virtualNamedLabel p bank h xs hx) :=
  readerConventionalLabelStrict p t (virtualCompressedBank bank p t) (virtualCompressedScoped bank p t)
    _ 0 (truthHistory _ _) (compressedHistoryOperator _ _ _ _) (virtualNamedHistory p bank h) xs n hx hy

#print axioms virtualNamedHistory
#print axioms virtualNamedLabelStrict
end ParameterFreeReaders.Buchholz.ID.Candidates
