import ParameterFreeReadersCoding.DependencyGroupedSource
import ParameterFreeReadersRank.AnalyticQueryRanks
set_option autoImplicit false
namespace ParameterFreeReaders
open Aperture.Bridge Aperture.KB Numeric Ordinal
open Buchholz.ID Buchholz.ID.Candidates
open Buchholz.ID.ND (compressedHistoryOperator)

theorem sourceHistoryBelowLevel (p : PR 3) {D : List NamedTy} {t : Term} {A : NamedTy}
    (bank : Acyclic D) (h : PositiveTyped D [] t A) (B : Bank) (hB : B.scoped)
    (hOp : B.operator 0=accessibilityOperator 0)
    (d : StandardProof B (runtimeTruth (augmentedHistoryPR p t) p) [pointAtom 0])
    (m : Nat) (hLen : B.operators.length=m) :
    let := positivePRHistoryWO p bank h
    Ordinal.type (PRHistoryRelation p t)<Buchholz.finiteLevelOrdinal m := by
  let := positivePRHistoryWO p bank h
  let := RootCut.wo d hOp
  have hm : 0<m := by rw [←hLen]; exact B.accessibilityNonempty 0 hOp
  let := Buchholz.presentationWellOrder m (3+d.compileClosed.degree) hm (by omega)
  have ht:=readerHistoryTypeBound p bank h B hB _ 0 (truthHistory _ _) hOp d
  have he:=RootCut.presentationType d hOp
  have hh:=presentationOrdinalEq B.operators.length m (3+d.compileClosed.degree)
    hLen (B.accessibilityNonempty 0 hOp) hm (by omega)
  exact (ht.trans_eq (he.symm.trans hh)).trans (Buchholz.cutLevelStrictBound _ _ hm (by omega))

theorem dependencyNamedHistoryUpper (p : PR 3) {D : List NamedTy} {t : Term} {A : NamedTy}
    (bank : Acyclic D) (h : PositiveTyped D [] t A) :
    let := positivePRHistoryWO p bank h
    Ordinal.type (PRHistoryRelation p t)<Buchholz.finiteLevelOrdinal (dependencyHeight D+1) :=
  sourceHistoryBelowLevel p bank h ((dependencyGroupPlan bank p t).bank eqSymbol)
    ((dependencyGroupPlan bank p t).bankScoped eqSymbol) (dependencyGroupHistoryOp bank p t)
    (dependencyNamedHistory p bank h) _ (dependencyGroupLength bank p t)

theorem NamedCompilation.compressedHistoryUpper {t a} (c : NamedCompilation t a) (p : PR 3) :
    let := positivePRHistoryWO p c.acyclic c.positive
    Ordinal.type (PRHistoryRelation p t)<Buchholz.finiteLevelOrdinal (1+c.bank.length) :=
  sourceHistoryBelowLevel p c.acyclic c.positive (virtualCompressedBank c.acyclic p t)
    (virtualCompressedScoped c.acyclic p t) (compressedHistoryOperator _ _ _ _)
    (c.compressedAnalyticSource p) _ (virtualCompressedLength c.acyclic p t)

theorem LevelTyped.groupedHistoryUpper {m t a} (h : LevelTyped m [] t a) (p : PR 3) :
    let := positivePRHistoryWO p h.analyticCompilation.val.acyclic h.analyticCompilation.val.positive
    Ordinal.type (PRHistoryRelation p t)<Buchholz.finiteLevelOrdinal (m+1) :=
  let c:=h.analyticCompilation.val
  let hm:=h.analyticCompilation.property
  sourceHistoryBelowLevel p c.acyclic c.positive ((namedGroupPlan c p m hm).bank eqSymbol)
    ((namedGroupPlan c p m hm).bankScoped eqSymbol) (c.groupedAnalyticHistoryOp p m hm)
    (c.groupedAnalyticSource p m hm) _ (c.groupedAnalyticBankLength p m hm)

theorem Typed.dependencyHistoryUpper {t a} (h : Typed [] t a) (p : PR 3) :
    let := positivePRHistoryWO p h.analyticCompilation.acyclic h.analyticCompilation.positive
    Ordinal.type (PRHistoryRelation p t)<Buchholz.finiteLevelOrdinal (dependencyHeight h.analyticCompilation.bank+1) :=
  dependencyNamedHistoryUpper p h.analyticCompilation.acyclic h.analyticCompilation.positive

theorem Typed.dependencyFullRankUpper {t a} (h : Typed [] t a) (p : PR 3) :
    fullRootRank h (dispatch p)<Buchholz.finiteLevelOrdinal (dependencyHeight h.analyticCompilation.bank+1) := by
  let := historyKBWellOrder h (dispatch p)
  let := positivePRHistoryWO p h.analyticCompilation.acyclic h.analyticCompilation.positive
  exact (fullRankBelowKB h (dispatch p)).trans_le (le_of_lt ((h.analyticLegalHistoryLePR p).trans_lt (h.dependencyHistoryUpper p)))

theorem Typed.dependencyQueryRankUpper {t a} (h : Typed [] t a) (p : PR 3) :
    queryRootRank h (dispatch p)<Buchholz.finiteLevelOrdinal (dependencyHeight h.analyticCompilation.bank+1) :=
  (queryLeFull h _).trans_lt (h.dependencyFullRankUpper p)

theorem Typed.compressedFullRankUpper {t a} (h : Typed [] t a) (p : PR 3) :
    fullRootRank h (dispatch p)<Buchholz.finiteLevelOrdinal (1+h.analyticCompilation.bank.length) := by
  let := historyKBWellOrder h (dispatch p)
  let := positivePRHistoryWO p h.analyticCompilation.acyclic h.analyticCompilation.positive
  exact (fullRankBelowKB h (dispatch p)).trans_le
    (le_of_lt ((h.analyticLegalHistoryLePR p).trans_lt (h.analyticCompilation.compressedHistoryUpper p)))

theorem Typed.compressedQueryRankUpper {t a} (h : Typed [] t a) (p : PR 3) :
    queryRootRank h (dispatch p)<Buchholz.finiteLevelOrdinal (1+h.analyticCompilation.bank.length) :=
  (queryLeFull h _).trans_lt (h.compressedFullRankUpper p)

theorem LevelTyped.groupedFullRankUpper {m t a} (h : LevelTyped m [] t a) (p : PR 3) :
    fullRootRank h.typed (dispatch p)<Buchholz.finiteLevelOrdinal (m+1) := by
  let := historyKBWellOrder h.typed (dispatch p)
  let := positivePRHistoryWO p h.analyticCompilation.val.acyclic h.analyticCompilation.val.positive
  exact (fullRankBelowKB h.typed (dispatch p)).trans_le
    (le_of_lt ((h.typed.analyticLegalHistoryLePR p).trans_lt (h.groupedHistoryUpper p)))

theorem LevelTyped.groupedQueryRankUpper {m t a} (h : LevelTyped m [] t a) (p : PR 3) :
    queryRootRank h.typed (dispatch p)<Buchholz.finiteLevelOrdinal (m+1) :=
  (queryLeFull h.typed _).trans_lt (h.groupedFullRankUpper p)

#print axioms Typed.compressedFullRankUpper
#print axioms Typed.compressedQueryRankUpper
#print axioms LevelTyped.groupedFullRankUpper
#print axioms LevelTyped.groupedQueryRankUpper
#print axioms dependencyNamedHistoryUpper
#print axioms NamedCompilation.compressedHistoryUpper
#print axioms LevelTyped.groupedHistoryUpper
#print axioms Typed.dependencyFullRankUpper
#print axioms Typed.dependencyQueryRankUpper
end ParameterFreeReaders
