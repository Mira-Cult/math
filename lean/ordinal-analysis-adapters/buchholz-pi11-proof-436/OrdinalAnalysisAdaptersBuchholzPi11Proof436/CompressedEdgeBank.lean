import OrdinalAnalysisAdaptersBuchholzPi11Proof436.RelativeRowInstances
import ParameterFreeReadersCoding.VirtualAnalyticBank
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open Aperture.Bridge
open ParameterFreeReaders
open _root_.ParameterFreeReaders.Buchholz.ID.ND
  (historyPhi historyPhiUnary historyPhiAlias phiLower mapLower compressedAliasOperator
   compressedHistoryOperator relationOperator oracleTableRelScope oracleGoodScope)

def compressedEdge (D : List NamedTy) (p : PR 3) (t : ParameterFreeReaders.Term) : Nat→Formula
  | 0=>.arith 0 [.var 0,.var 1] true
  | j+1=>(analyticEdge D (3+j)).mapRows (historyPhi p t eqSymbol)

theorem compressedEdgeLower {D : List NamedTy} (bank : Acyclic D) (p : PR 3)
    (t : ParameterFreeReaders.Term) (i : Nat) (hi : i<1+D.length) :
    (compressedEdge D p t i).lower i := by
  cases i with
  | zero=>trivial
  | succ j=>
    have hj:3+j<(analyticEdges D).length:=by simp [analyticEdges];omega
    have he:(analyticEdges D)[3+j]=analyticEdge D (3+j):=by
      exact List.getElem_ofFn (f:=fun k : Fin (3+D.length)=>analyticEdge D k.val) (by simp;omega)
    have hh:=analyticEdgesLower bank (3+j) hj
    rw [he] at hh
    unfold compressedEdge
    have e:3+j-2=j+1:=by omega
    have hm:=mapLower (historyPhi p t eqSymbol) (3+j) (3+j-2) (fun k hk=>phiLower p t eqSymbol (3+j) k (by omega) hk) _ hh
    simpa only [e] using hm

theorem compressedEdgeScope {D : List NamedTy} (p : PR 3) (t : ParameterFreeReaders.Term)
    (i k : Nat) (hk:k∈(compressedEdge D p t i).free) : k<2 := by
  cases i with
  | zero=>simp [compressedEdge,Formula.free,NTerm.free] at hk;omega
  | succ j=>
    have hh:=Formula.mapRowsFree _ (historyPhiUnary p t eqSymbol) _ hk
    unfold analyticEdge at hh
    simp only [show ¬3+j<3 by omega,ite_false,show 3+j-3=j by omega] at hh
    exact oracleTableRelScope _ (oracleGoodScope _ _ _) k hh

theorem compressedEdgeOperator {D : List NamedTy} (bank : Acyclic D) (p : PR 3)
    (t : ParameterFreeReaders.Term) (i : Nat) (hi : i<1+D.length) :
    (virtualCompressedBank bank p t).operator i=relationOperator i (compressedEdge D p t i) := by
  cases i with
  | zero=>exact compressedHistoryOperator _ _ _ _
  | succ j=>
    have hj:j<D.length:=by omega
    let A:=D[j]
    have get:D[j]?=some A:=List.getElem?_eq_some_iff.mpr ⟨hj,rfl⟩
    have h:=compressedAliasOperator (virtualAnalyticBank bank p t) p t eqSymbol (3+j) (by omega)
    rw [show 3+j-2=j+1 by omega] at h
    unfold virtualCompressedBank
    rw [←h,virtualAnalyticOperator _ _ _ _ (by omega),analyticBankNew bank j A get]
    unfold analyticAliasOperator relationOperator compressedEdge
    simp only [Formula.mapRows,Formula.mapRowsNeg]
    rw [historyPhiAlias _ _ _ _ (by omega)]
    simp only [show 3+j-2=j+1 by omega]
    unfold analyticEdge
    simp only [ite_eq_right (by omega : ¬3+j<3),show 3+j-3=j by omega,get,Option.getD_some]
    rfl

#print axioms compressedEdgeLower
#print axioms compressedEdgeScope
#print axioms compressedEdgeOperator
end ParameterFreeReaders.Buchholz.ID.Candidates
