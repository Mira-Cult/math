import OrdinalAnalysisAdaptersBuchholzPi11Proof436.CompressedLiteralTop
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open Aperture.Bridge ParameterFreeReaders Numeric
open L2Logic.Arithmetized L2Logic.L2 L2Logic.ACA0.Context LogicCommon.Hilbert
open L2Logic.Pi11CA0.Accessibility

def topEdge : Formula := .arith 0 [.var 0,.var 1] true

def topRowData (p : PR 3) (t : ParameterFreeReaders.Term) : Data :=
  runtimeRowData (augmentedHistoryPR p t) p 0 topEdge (by trivial)

def topProgressFormula (p : PR 3) (t : ParameterFreeReaders.Term) (S : Nat) : L2Form :=
  .all1 S (.imp (prog (topRowData p t) S) (.mem .zero S))

theorem topProgressClosed (p : PR 3) (t : ParameterFreeReaders.Term) (S : Nat) :
    (topProgressFormula p t S).freeSetVars=[] := by
  simp [topProgressFormula,topRowData,prog,pred,my,mem,runtimeRowData,edgeFormula,topEdge,
    nnfRelation,signRel,positiveRel,Relation.compile,Form.freeSetVars,Form.subst0,L2Logic.ofPA_freeSetVars_nil]

theorem compressedDataBound {D : List NamedTy} (bank : Acyclic D) (p : PR 3) (t : ParameterFreeReaders.Term)
    (d : Data) (hd : d∈compressedRowData bank p t) :
    ∀ X∈(rowSpec d).freeSetVars,X<1+D.length := by
  unfold compressedRowData runtimeBankData at hd
  obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hd
  have h:=List.mem_range.mp hi
  have hl : i<1+D.length:=by simpa [compressedEdges] using h
  intro X hx
  exact Nat.lt_of_le_of_lt (runtimeBankRowBound _ _ _ _ i X hx) hl

/-- Actual object-theoretic accessibility of the augmented top, with
only the finite source arithmetic roster left as a literal derivability
obligation. The comprehension witnesses are completely discharged. -/
theorem compressedTopProgress (p : PR 3)
    {D : List NamedTy} {t : ParameterFreeReaders.Term} {A : NamedTy}
    (bank : Acyclic D) (h : PositiveTyped D [] t A)
    (atoms : ∀ q∈(virtualNamedHistory p bank h).atomicRoster,
      RelativeSequent L2Logic.Pi11CA0.Extra (augmentedHistoryPR p t) p
        ((compressedRowData bank p t).map rowSpec) q) :
    L2Logic.Pi11CA0.Derives (topProgressFormula p t (1+D.length)) := by
  let ds:=compressedRowData bank p t
  let Γ:=ds.map rowSpec
  let S:=1+D.length
  let d:=topRowData p t
  have topMember : d∈ds:=compressedRowMember bank p t 0 (by omega)
  have row : Deriv L2Logic.Pi11CA0.Extra Γ (rowSpec d) := hyp (List.mem_map.mpr ⟨_,topMember,rfl⟩)
  have ht:=compressedLiteralTop p bank h atoms
  have body : Deriv L2Logic.Pi11CA0.Extra Γ (topProgressFormula p t S) := by
    apply gen1
    apply introImp
    let Δ:=Γ++[prog d S]
    have ext : ∀ f∈Γ,f∈Δ:=fun _ hf=>List.mem_append_left _ hf
    have incl:=rowLeastSet (augmentedHistoryPR p t) p 0 topEdge (by trivial) S
      (weaken row ext) (hyp (p:=prog d S) (by simp [Δ]))
    have at0 : Deriv L2Logic.Pi11CA0.Extra Δ (.imp (.mem .zero 0) (.mem .zero S)) := by
      simpa [L2Logic.L2.Form.subst0,PALogic.Spec.PA.Term.subst] using all0Elim incl .zero (by trivial)
    exact mp at0 (weaken ht ext)
    intro f hf hs
    obtain ⟨e,he,rfl⟩:=List.mem_map.mp hf
    exact (Nat.lt_irrefl _ (compressedDataBound bank p t e he S hs))
  change Deriv L2Logic.Pi11CA0.Extra [] (topProgressFormula p t S)
  exact dischargeBank [] ds (topProgressFormula p t S) (compressedRowFresh bank p t)
    (fun e he=>by rw [topProgressClosed];simp) (by simpa [Γ] using body)

#print axioms compressedTopProgress
end ParameterFreeReaders.Buchholz.ID.Candidates
