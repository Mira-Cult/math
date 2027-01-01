import OrdinalAnalysisAdaptersPAClockReflection436.FullSourceLeafRead
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace PALogic.Spec.PA.Signed.Preproof.FullSource
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Preproof
open PALogic.Spec.PA.Signed.MacroPrefix
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M:Type}[Ops M][Model M]
private theorem nL (a b:Nat)(h:a≠b):(lit a:M)≠lit b:=fun e=>h (litInjective a b e)

/-- Reverse checker readback: exactly the permitted finite family
constructors, not a truth assertion or arbitrary program search. -/
theorem macroCheckCases (p:M)(h:at1 macroCheckPR p=O):
    ∃ m:SourceMacro, p=macroNodeM (macroIndex m) m (SourceLeaf.stateM p) (at1 auxP p)∧
      NormalizedMacro.Valid m.rawFamily (SourceLeaf.stateM p):=by
  by_cases t:∃ m:SourceMacro,SourceLeaf.familyM p=lit (macroIndex m)
  · obtain ⟨m,hm⟩:=t
    unfold macroCheckPR at1 at h
    rw [macroChoiceRead m _ _ _ _ hm,eqIfE',macroNodeRead,Equations.proj,←macroNodeExact] at h
    change (if macroNodeM (macroIndex m) m (SourceLeaf.stateM p) (at1 auxP p)=p then _ else _)=(O:M) at h
    split at h
    · rename_i eq
      rw [oneE] at h
      exact ⟨m,eq.symm,(NormalizedMacro.guardExact _ _).mp h⟩
    · rw [Equations.zero] at h;exact False.elim (Equations.nz _ h.symm)
  · unfold macroCheckPR at1 at h
    rw [macroChoiceOther,Equations.zero] at h
    · exact False.elim (Equations.nz _ h.symm)
    · intro m e;exact t ⟨m,e⟩

theorem arithCheckCases (p:M)(h:at1 arithCheckPR p=O):
    p=arithNodeM (SourceLeaf.stateM p) (at1 auxP p)∧Arithmetic.Proper.Guard (SourceLeaf.stateM p):=by
  unfold arithCheckPR at1 at h
  rw [eqIfE',constE] at h
  by_cases t:SourceLeaf.familyM p=lit 10
  · rw [ite_eq_left (show eval SourceLeaf.familyP (push p Fin.elim0)=lit 10 from t),eqIfE',arithNodeRead,Equations.proj,←arithNodeExact] at h
    change (if arithNodeM (SourceLeaf.stateM p) (at1 auxP p)=p then _ else _)=(O:M) at h
    split at h
    · rename_i e
      rw [oneE] at h
      exact ⟨e.symm,(Arithmetic.Proper.guardExact _).mp h⟩
    · rw [Equations.zero] at h;exact False.elim (Equations.nz _ h.symm)
  · rw [ite_eq_right (show eval SourceLeaf.familyP (push p Fin.elim0)≠lit 10 from t),Equations.zero] at h
    exact False.elim (Equations.nz _ h.symm)

theorem admittedCases (p:M)(h:at1 leafCheckPR p=O):
    (p=UnifiedSource.leafM (SourceLeaf.familyM p) (SourceLeaf.stateM p) (at1 auxP p) ∧
      UnifiedSource.Guard (SourceLeaf.familyM p) (SourceLeaf.stateM p) (at1 auxP p))∨
    (∃ m:SourceMacro, p=macroNodeM (macroIndex m) m (SourceLeaf.stateM p) (at1 auxP p)∧
      NormalizedMacro.Valid m.rawFamily (SourceLeaf.stateM p))∨
    (p=arithNodeM (SourceLeaf.stateM p) (at1 auxP p)∧Arithmetic.Proper.Guard (SourceLeaf.stateM p)):=by
  unfold leafCheckPR at1 at h
  rw [eqIfE',constE] at h
  by_cases old:at1 UnifiedSource.leafCheckPR p=O
  · exact .inl ((UnifiedSource.checkExact p).mp old)
  · rw [ite_eq_right (show eval UnifiedSource.leafCheckPR (push p Fin.elim0)≠lit 1 from old),eqIfE',constE] at h
    by_cases mac:at1 macroCheckPR p=O
    · exact .inr (.inl (macroCheckCases p mac))
    · rw [ite_eq_right (show eval macroCheckPR (push p Fin.elim0)≠lit 1 from mac)] at h
      exact .inr (.inr (arithCheckCases p h))

#print axioms admittedCases
end PALogic.Spec.PA.Signed.Preproof.FullSource
