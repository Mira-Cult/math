import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyCanonicalTaskZero
import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyAnalyticAlias
import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyLiteralNamedHistory
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
namespace ParameterFreeReaders.Buchholz.ID.ND
open Candidates Aperture.Bridge PRSource
structure RelativeCompleteReady (B : Bank) (history : PR 2) (op : PR 3) where
  base : RelativeReady B history op
  cellTotal : ∀ {i j oracle : Nat} {F : Formula}
    (b : OracleReverseBank B (runtimeTruth history op) i j ltSymbol eqSymbol oracle F),ReadyBranchCellTotal b
  cellUnique : ∀ {i j oracle : Nat} {F : Formula}
    (b : OracleReverseBank B (runtimeTruth history op) i j ltSymbol eqSymbol oracle F),ReadyBranchCellUnique b
  cellTransport : ∀ {i j oracle : Nat} {F : Formula}
    (b : OracleReverseBank B (runtimeTruth history op) i j ltSymbol eqSymbol oracle F) (r j x y : NTerm),
      ReadyProof.D B history op [tableCell i ltSymbol b.rel r j x,.arith eqSymbol [x,y] true]
        (tableCell i ltSymbol b.rel r j y)

noncomputable def ReadyOracleReverseBank.ofComplete {B : Bank} {history : PR 2} {op : PR 3} {i j oracle : Nat} {F : Formula}
    (b : OracleReverseBank B (runtimeTruth history op) i j ltSymbol eqSymbol oracle F)
    (C : RelativeCompleteReady B history op) : ReadyOracleReverseBank B history op i j oracle F :=
  ⟨b,fun r e tag {Γ} {q} hr body=>withEntryR b (C.cellTotal b) r e tag (Γ:=Γ) (q:=q) hr body,
    fun r {Γ} hr hl c hc τ h=>clauseR b C.base r (Γ:=Γ) hr hl c hc τ h,
    headerR b C.base,
    fun r e k tag=>canonicalTaskZeroR b.parity i b.rel b.relScope b.hLt b.hEq r e k tag (C.cellUnique b),
    C.cellTransport b⟩
end ParameterFreeReaders.Buchholz.ID.ND
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open ParameterFreeReaders Aperture.Bridge Numeric
open _root_.ParameterFreeReaders.Buchholz.ID.ND (RelativeCompleteReady OracleReverseBank accessibilityOperatorAt ReadyOracleReverseBank)
theorem readyNamedHistoryWOOfRelative (p : PR 3) {D : List NamedTy} {t : ParameterFreeReaders.Term} {A : NamedTy}
    (bank : Acyclic D) (h : PositiveTyped D [] t A)
    (C : RelativeCompleteReady (virtualAnalyticBank bank p t) (augmentedHistoryPR p t) p) :
    L2Logic.Pi11CA0.Derives (originalHistoryWOFormula p t) := by
  apply readyNamedHistoryWO p bank h
  intro n K he
  let B:=virtualAnalyticBank bank p t
  let H:=augmentedHistoryPR p t
  have hLen : B.operators.length=3+D.length:=virtualAnalyticLength bank p t
  have hNum : B.operator 1=accessibilityOperatorAt 1 ltSymbol:=by
    rw [virtualAnalyticOperator bank p t 1 (by decide)]
    exact analyticBankOld bank 1 (by decide)
  have hc:=acyclicLookup bank he
  have hn:=List.getElem?_eq_some_iff.mp he |>.1
  have hA : B.operator (3+n)=analyticAliasOperator D.length n K:=by
    rw [virtualAnalyticOperator bank p t _ (by omega)]
    exact analyticBankNew bank n K he
  let b : OracleReverseBank B (runtimeTruth H p) (3+n) 1 ltSymbol eqSymbol (3+D.length)
      (aliasTemplate (codedRuntimeSymbols 2) D.length K) :=
    ⟨runtimeParity H p,truthLt H p,truthEq H p,hA,by omega,hNum,by omega⟩
  exact ⟨analyticAliasProofR H p D.length n K hc.1 hc.2.1 hn hc.2.2 (ReadyOracleReverseBank.ofComplete b C)⟩
theorem originalTypedHistoryWOOfRelative (p : PR 3) {t : ParameterFreeReaders.Term} {A : Ty} (h : Typed [] t A)
    (C : RelativeCompleteReady (virtualAnalyticBank h.analyticCompilation.acyclic p t) (augmentedHistoryPR p t) p) :
    L2Logic.Pi11CA0.Derives (originalHistoryWOFormula p t) :=
  readyNamedHistoryWOOfRelative p h.analyticCompilation.acyclic h.analyticCompilation.positive C
#print axioms originalTypedHistoryWOOfRelative
end ParameterFreeReaders.Buchholz.ID.Candidates
