import OrdinalAnalysisAdaptersPAClockReflection436.CompleteSourcePairedRead
import OrdinalAnalysisAdaptersPAClockReflection436.FullSourceAdmissionCases
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace PALogic.Spec.PA.Signed.Preproof.CompleteSource
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Preproof
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M:Type}[Ops M][Model M]

theorem pairedCheckCases (p:M)(h:at1 pairedCheckPR p=O):
    p=pairedNodeM (SourceLeaf.stateM p) (at1 auxP p)∧PairedProper.Valid (SourceLeaf.stateM p):=by
  unfold pairedCheckPR at1 at h
  rw [eqIfE',constE] at h
  by_cases t:SourceLeaf.familyM p=lit 11
  · rw [ite_eq_left (show eval SourceLeaf.familyP (push p Fin.elim0)=lit 11 from t),eqIfE',pairedNodeRead,Equations.proj,←pairedNodeExact] at h
    change (if pairedNodeM (SourceLeaf.stateM p) (at1 auxP p)=p then _ else _)=(O:M) at h
    split at h
    · rename_i e
      rw [oneE] at h
      exact ⟨e.symm,(PairedProper.guardExact _).mp h⟩
    · rw [Equations.zero] at h;exact False.elim (Equations.nz _ h.symm)
  · rw [ite_eq_right (show eval SourceLeaf.familyP (push p Fin.elim0)≠lit 11 from t),Equations.zero] at h
    exact False.elim (Equations.nz _ h.symm)

theorem prefixCheckCases (p:M)(h:at1 prefixCheckPR p=O):
    p=prefixNodeM (SourceLeaf.stateM p) (at1 auxP p)∧PairedPrefix.Valid (SourceLeaf.stateM p) (at1 auxP p):=by
  unfold prefixCheckPR at1 at h
  rw [eqIfE',constE] at h
  by_cases t:SourceLeaf.familyM p=lit 12
  · rw [ite_eq_left (show eval SourceLeaf.familyP (push p Fin.elim0)=lit 12 from t),eqIfE',prefixNodeRead,Equations.proj,←prefixNodeExact] at h
    change (if prefixNodeM (SourceLeaf.stateM p) (at1 auxP p)=p then _ else _)=(O:M) at h
    split at h
    · rename_i e
      rw [twoE] at h
      exact ⟨e.symm,(PairedPrefix.guardExact _ _).mp h⟩
    · rw [Equations.zero] at h;exact False.elim (Equations.nz _ h.symm)
  · rw [ite_eq_right (show eval SourceLeaf.familyP (push p Fin.elim0)≠lit 12 from t),Equations.zero] at h
    exact False.elim (Equations.nz _ h.symm)

theorem admittedCases (p:M)(h:at1 leafCheckPR p=O):
    at1 FullSource.leafCheckPR p=O∨
    (p=pairedNodeM (SourceLeaf.stateM p) (at1 auxP p)∧PairedProper.Valid (SourceLeaf.stateM p))∨
    (p=prefixNodeM (SourceLeaf.stateM p) (at1 auxP p)∧PairedPrefix.Valid (SourceLeaf.stateM p) (at1 auxP p)):=by
  unfold leafCheckPR at1 at h
  rw [eqIfE',constE] at h
  by_cases old:at1 FullSource.leafCheckPR p=O
  · exact .inl old
  · rw [ite_eq_right (show eval FullSource.leafCheckPR (push p Fin.elim0)≠lit 1 from old),eqIfE',constE] at h
    by_cases pair:at1 pairedCheckPR p=O
    · exact .inr (.inl (pairedCheckCases p pair))
    · rw [ite_eq_right (show eval pairedCheckPR (push p Fin.elim0)≠lit 1 from pair)] at h
      exact .inr (.inr (prefixCheckCases p h))

#print axioms admittedCases
end PALogic.Spec.PA.Signed.Preproof.CompleteSource
