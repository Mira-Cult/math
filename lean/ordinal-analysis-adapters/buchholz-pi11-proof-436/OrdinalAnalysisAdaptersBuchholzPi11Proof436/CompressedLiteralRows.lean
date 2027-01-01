import OrdinalAnalysisAdaptersBuchholzPi11Proof436.CompressedEdgeBank
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open Aperture.Bridge ParameterFreeReaders Numeric
open L2Logic.Arithmetized L2Logic.L2 L2Logic.ACA0.Context
open L2Logic.Pi11CA0.Accessibility

def compressedEdges (D : List NamedTy) (p : PR 3) (t : ParameterFreeReaders.Term) : List Formula :=
  List.ofFn (fun i : Fin (1+D.length)=>compressedEdge D p t i.val)

theorem compressedEdgesAt (D : List NamedTy) (p : PR 3) (t : ParameterFreeReaders.Term)
    (i : Nat) (hi : i<(compressedEdges D p t).length) :
    (compressedEdges D p t)[i]=compressedEdge D p t i := by
  exact List.getElem_ofFn (f:=fun i : Fin (1+D.length)=>compressedEdge D p t i.val) (by simpa [compressedEdges] using hi)

theorem compressedEdgesLower {D : List NamedTy} (bank : Acyclic D) (p : PR 3) (t : ParameterFreeReaders.Term) :
    ∀ i (hi:i<(compressedEdges D p t).length),((compressedEdges D p t)[i]).lower i := by
  intro i hi
  rw [compressedEdgesAt D p t i hi]
  exact compressedEdgeLower bank p t i (by simpa [compressedEdges] using hi)

def compressedRowData {D : List NamedTy} (bank : Acyclic D) (p : PR 3) (t : ParameterFreeReaders.Term) : List Data :=
  runtimeBankData (augmentedHistoryPR p t) p (compressedEdges D p t) (compressedEdgesLower bank p t)

theorem compressedRowFresh {D : List NamedTy} (bank : Acyclic D) (p : PR 3) (t : ParameterFreeReaders.Term) :
    BankFresh [] (compressedRowData bank p t) :=
  runtimeBankDataFresh _ _ _ _

theorem compressedRowExists {D : List NamedTy} (bank : Acyclic D) (p : PR 3) (t : ParameterFreeReaders.Term) :
    L2Logic.Pi11CA0.Derives (existsBank (compressedRowData bank p t) (allRows (compressedRowData bank p t))) :=
  finiteBankDerives _ (compressedRowFresh bank p t)

theorem compressedRowMember {D : List NamedTy} (bank : Acyclic D) (p : PR 3) (t : ParameterFreeReaders.Term)
    (i : Nat) (hi : i<1+D.length) :
    runtimeRowData (augmentedHistoryPR p t) p i (compressedEdge D p t i) (compressedEdgeLower bank p t i hi)
      ∈ compressedRowData bank p t := by
  unfold compressedRowData runtimeBankData
  apply List.mem_map.mpr
  refine ⟨i,List.mem_range.mpr (by simpa [compressedEdges] using hi),?_⟩
  unfold runtimeBankRow
  rw [dite_eq_left (by simpa [compressedEdges] using hi)]
  have aux (A B : Formula) (h : A=B) (ha : A.lower i) (hb : B.lower i) :
      runtimeRowData (augmentedHistoryPR p t) p i A ha=runtimeRowData (augmentedHistoryPR p t) p i B hb := by
    subst B
    rfl
  exact aux _ _ (compressedEdgesAt _ _ _ _ _) _ _

theorem compressedLiteralRows {T : L2Form→Prop} {D : List NamedTy} (bank : Acyclic D) (p : PR 3)
    (t : ParameterFreeReaders.Term) :
    RelativeRows T (augmentedHistoryPR p t) p ((compressedRowData bank p t).map rowSpec)
      (virtualCompressedBank bank p t) := by
  constructor
  · intro i hi u
    have hi':i<1+D.length:=by simpa only [virtualCompressedLength] using hi
    intro n ts Γ hs h
    exact relativeRelationClosure (T:=T) _ _ _ i _ (compressedEdgeLower bank p t i hi')
      (fun k hk=>compressedEdgeScope p t i k hk) (compressedEdgeOperator bank p t i hi')
      (fun Γ h=>h _ (List.mem_map.mpr ⟨_,compressedRowMember bank p t i hi',rfl⟩)) u ts Γ hs h
  · intro i hi F u
    have hi':i<1+D.length:=by simpa only [virtualCompressedLength] using hi
    intro n ts Γ hs h
    exact relativeRelationLeast (T:=T) _ _ _ i _ (compressedEdgeLower bank p t i hi')
      (fun k hk=>compressedEdgeScope p t i k hk) (compressedEdgeOperator bank p t i hi')
      (fun Γ h=>h _ (List.mem_map.mpr ⟨_,compressedRowMember bank p t i hi',rfl⟩)) F u ts Γ hs h

#print axioms compressedRowExists
#print axioms compressedLiteralRows
end ParameterFreeReaders.Buchholz.ID.Candidates
