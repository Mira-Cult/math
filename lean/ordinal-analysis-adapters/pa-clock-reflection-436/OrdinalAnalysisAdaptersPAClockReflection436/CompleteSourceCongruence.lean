import OrdinalAnalysisAdaptersPAClockReflection436.CompleteSourceCode
import OrdinalAnalysisAdaptersPAClockReflection436.FullSourceLeafRead
import OrdinalAnalysisAdaptersPAClockReflection436.ProperLocalCongruence
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace PALogic.Spec.PA.Signed.Preproof.CompleteSource
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Preproof
open PALogic.Spec.PA.Signed.MacroPrefix
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M:Type}[Ops M][Model M]
private theorem nL (a b:Nat)(h:a≠b):(lit a:M)≠lit b:=fun e=>h (litInjective a b e)

theorem oldInclusion (p:M)(h:at1 FullSource.leafCheckPR p=O):at1 leafCheckPR p=O:=by
  unfold leafCheckPR at1
  rw [eqIfE',constE,ite_eq_left (show eval FullSource.leafCheckPR (push p Fin.elim0)=lit 1 from h)];rfl

theorem oldCore (p:M)(h:properCore FullSource.leafCheckPR p):properCore leafCheckPR p:=
  properCoreMono _ _ oldInclusion p h

/-- The previously checked finite family admits only its original
families. In particular an admitted old leaf cannot be mistaken for
one of the two paired-family rows introduced below. -/
theorem oldNotPair (p:M)(h:at1 FullSource.leafCheckPR p=O):
    SourceLeaf.familyM p≠lit 11 ∧ SourceLeaf.familyM p≠lit 12:=by
  unfold FullSource.leafCheckPR at1 at h
  rw [eqIfE',constE] at h
  by_cases old:at1 UnifiedSource.leafCheckPR p=O
  · have exactG:=(UnifiedSource.checkExact p).mp old
    rcases exactG.2 with ⟨t,_⟩|⟨t,_⟩|⟨t,_⟩|⟨t,_⟩|⟨t,_⟩
    · rw [t];exact ⟨nL 0 11 (by decide),nL 0 12 (by decide)⟩
    · rw [t];exact ⟨nL 1 11 (by decide),nL 1 12 (by decide)⟩
    · rw [t];exact ⟨nL 2 11 (by decide),nL 2 12 (by decide)⟩
    · rw [t];exact ⟨nL 3 11 (by decide),nL 3 12 (by decide)⟩
    · rw [t];exact ⟨nL 4 11 (by decide),nL 4 12 (by decide)⟩
  · rw [ite_eq_right (show eval UnifiedSource.leafCheckPR (push p Fin.elim0)≠lit 1 from old),eqIfE',constE] at h
    have both (a:Nat)(ea:SourceLeaf.familyM p=lit a)(ne10:a≠10)
      (nem:∀ m:SourceMacro,a≠FullSource.macroIndex m):False:=by
      have macroZero:at1 FullSource.macroCheckPR p=Z:=by
        unfold FullSource.macroCheckPR at1
        rw [FullSource.macroChoiceOther,Equations.zero]
        intro m
        change SourceLeaf.familyM p≠lit (FullSource.macroIndex m)
        rw [ea];exact nL _ _ (nem m)
      have arithZero:at1 FullSource.arithCheckPR p=Z:=by
        unfold FullSource.arithCheckPR at1
        have neq:SourceLeaf.familyM p≠lit 10:=by rw [ea];exact nL a 10 ne10
        rw [eqIfE',constE,ite_eq_right (show eval SourceLeaf.familyP (push p Fin.elim0)≠lit 10 from neq),Equations.zero]
      rw [ite_eq_right (show eval FullSource.macroCheckPR (push p Fin.elim0)≠lit 1 from fun e=>Equations.nz _ (macroZero.symm.trans e).symm)] at h
      exact Equations.nz _ ((arithZero.symm.trans h).symm)
    refine ⟨?_,?_⟩
    · intro e;exact both 11 e (by decide) (by intro m;cases m <;> decide)
    · intro e;exact both 12 e (by decide) (by intro m;cases m <;> decide)

theorem oldCapEqual (p:M)(h:at1 FullSource.leafCheckPR p=O):at1 FullSource.leafCapPR p=at1 leafCapPR p:=by
  unfold leafCapPR at1
  rw [eqIfE',constE,ite_eq_right (show eval SourceLeaf.familyP (push p Fin.elim0)≠lit 11 from (oldNotPair p h).1),eqIfE',constE,ite_eq_right (show eval SourceLeaf.familyP (push p Fin.elim0)≠lit 12 from (oldNotPair p h).2)]

theorem oldPoint (grow:PR 1)(p i res res0:M)(hp:properCore FullSource.leafCheckPR p)
    (h:localPoint FullSource.leafCheckPR FullSource.leafCapPR grow p i res res0):
    localPoint leafCheckPR leafCapPR grow p i res res0:=
  localPointCongrOnProper _ _ _ _ grow oldCore oldCapEqual p i res res0 hp h

#print axioms oldNotPair
#print axioms oldPoint
end PALogic.Spec.PA.Signed.Preproof.CompleteSource
