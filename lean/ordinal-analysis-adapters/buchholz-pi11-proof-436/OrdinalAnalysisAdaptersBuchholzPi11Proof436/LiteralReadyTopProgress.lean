import OrdinalAnalysisAdaptersBuchholzPi11Proof436.LiteralGraphReady
import OrdinalAnalysisAdaptersBuchholzPi11Proof436.LiteralHistoryWO
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open Aperture.Bridge ParameterFreeReaders Numeric
open L2Logic.Arithmetized L2Logic.L2 L2Logic.ACA0.Context LogicCommon.Hilbert
open L2Logic.Pi11CA0.Accessibility
theorem compressedTopProgressReady (p : PR 3)
    {D : List NamedTy} {t : ParameterFreeReaders.Term}
    (bank : Acyclic D)
    (proof : StandardProof (virtualCompressedBank bank p t) (runtimeTruth (augmentedHistoryPR p t) p) [.row 0 (.num 0) true])
    (ready : PRAReady (augmentedHistoryPR p t) p proof) :
    L2Logic.Pi11CA0.Derives (topProgressFormula p t (1+D.length)) := by
  let ds:=compressedRowData bank p t
  let Γ:=ds.map rowSpec
  let S:=1+D.length
  let d:=topRowData p t
  have topMember : d∈ds:=compressedRowMember bank p t 0 (by omega)
  have row : Deriv L2Logic.Pi11CA0.Extra Γ (rowSpec d) := hyp (List.mem_map.mpr ⟨_,topMember,rfl⟩)
  have ht := relativeTopProof proof (compressedLiteralRows bank p t) (T:=L2Logic.Pi11CA0.Extra)
      (fun q hq n ts Γ _ hd=>atomicGuardsPRA (augmentedHistoryPR p t) p q (ready q hq) ts Γ hd)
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

theorem originalHistoryWOOfReadyTop (p : PR 3) {D : List NamedTy} {t : ParameterFreeReaders.Term}
    (bank : Acyclic D)
    (proof : StandardProof (virtualCompressedBank bank p t) (runtimeTruth (augmentedHistoryPR p t) p) [.row 0 (.num 0) true])
    (ready : PRAReady (augmentedHistoryPR p t) p proof) :
    L2Logic.Pi11CA0.Derives (originalHistoryWOFormula p t) :=
  originalHistoryWOOfTop p t (1+D.length) (compressedTopProgressReady p bank proof ready)

#print axioms originalHistoryWOOfReadyTop
end ParameterFreeReaders.Buchholz.ID.Candidates
