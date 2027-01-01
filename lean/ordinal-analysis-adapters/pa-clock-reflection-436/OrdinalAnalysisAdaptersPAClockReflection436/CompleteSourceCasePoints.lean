import OrdinalAnalysisAdaptersPAClockReflection436.CompleteSourceOldPoint
import OrdinalAnalysisAdaptersPAClockReflection436.CompleteSourceIdentityDispatch
import OrdinalAnalysisAdaptersPAClockReflection436.FullSourceArithmeticDispatch
import OrdinalAnalysisAdaptersPAClockReflection436.FullSourceMacroEntry
import OrdinalAnalysisAdaptersPAClockReflection436.FullSourceMacroLocal
import OrdinalAnalysisAdaptersPAClockReflection436.FullSourceIdentityLocal
import OrdinalAnalysisAdaptersPAClockReflection436.FullSourceInductionLocal
import OrdinalAnalysisAdaptersPAClockReflection436.FullSourceGenPoint
import OrdinalAnalysisAdaptersPAClockReflection436.FullSourceMPPoint
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.Preproof.CompleteSource
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Preproof
open PALogic.Spec.PA.Signed.MacroPrefix
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M:Type}[Ops M][Model M]
private theorem nL (a b:Nat)(h:a≠b):(lit a:M)≠lit b:=fun e=>h (litInjective a b e)

theorem identityPoint (grow:PR 1)(gg:GrowLaw (M:=M) grow)(s i d:M)(h:ResourceIdentity.Valid s):
    Point grow (UnifiedSource.leafM (lit 2) s d) i:=by
  unfold Point
  have hi:=identityActualResult s i d
  have hz:=identityActualResult s Z d
  dsimp only at hi hz
  rw [hi.1,hi.2.1,hi.2.2,hz.1,hz.2.1,hz.2.2]
  exact oldPoint grow _ _ _ _ (FullSource.oldCore _ (UnifiedSource.leafProper (lit 2) s d (.inr (.inr (.inl ⟨rfl,h⟩))))) (FullSource.identityLocalPoint grow gg s i d h)

theorem macroPoint (grow:PR 1)(gg:GrowLaw (M:=M) grow)(m:SourceMacro)(s i d:M)(h:NormalizedMacro.Valid m.rawFamily s):
    Point grow (FullSource.macroNodeM (FullSource.macroIndex m) m s d) i:=by
  unfold Point
  have hi:=macroResult m s i d
  have hz:=macroResult m s Z d
  dsimp only at hi hz
  rw [hi.1,hi.2.1,hi.2.2,hz.1,hz.2.1,hz.2.2]
  have ri:=FullSource.macroResult m s (NormalizedMacro.canonicalReply m.rawFamily s i) d
  have rz:=FullSource.macroResult m s (NormalizedMacro.canonicalReply m.rawFamily s Z) d
  dsimp only at ri rz
  rw [ri.1,ri.2.1,ri.2.2,rz.1,rz.2.1,rz.2.2]
  exact oldPoint grow _ _ _ _ (FullSource.macroProper m s d h) (FullSource.macroLocalPoint grow gg m s i d h)

theorem arithmeticPoint (grow:PR 1)(gg:GrowLaw (M:=M) grow)(s i d:M)(h:Arithmetic.Proper.Guard s):
    Point grow (FullSource.arithNodeM s d) i:=by
  have family:SourceLeaf.familyM (FullSource.arithNodeM s d)=lit 10:=by
    rw [FullSource.arithNodeExact]
    unfold SourceLeaf.familyM SourceLeaf.familyP at1
    rw [oneE]
    change F (at1 dataP (nodeM (lit 7) (Arithmetic.arithSeq s) (at1 Arithmetic.Proper.rankPR s) Z Z (pairN (lit 10) s) d Z Z))=_
    rw [(nodeFields (lit 7:M) (Arithmetic.arithSeq s) (at1 Arithmetic.Proper.rankPR s) Z Z (pairN (lit 10) s) d Z Z).2.2.2.2.2.1,fstPair]
  apply oldPointSelected grow _ _ (FullSource.arithProper s d h)
  · rw [family];exact nL 10 11 (by decide)
  · rw [family];exact nL 10 12 (by decide)
  · rw [family];intro m;cases m <;> first | exact nL 10 5 (by decide) | exact nL 10 6 (by decide) | exact nL 10 7 (by decide) | exact nL 10 8 (by decide) | exact nL 10 9 (by decide)
  · rw [family];exact nL 10 2 (by decide)
  · rw [family];intro z;exact False.elim (nL 10 0 (by decide) z)
  · have hi:=FullSource.arithResult s i d
    have hz:=FullSource.arithResult s Z d
    dsimp only at hi hz
    rw [hi.1,hi.2.1,hi.2.2,hz.1,hz.2.1,hz.2.2]
    exact FullSource.arithmeticLocalPoint grow gg s i d h

theorem frameMP (grow:PR 1)(gg:GrowLaw (M:=M) grow)(s i d:M)(h:UnifiedSource.Guard0 s d)(tg:F (G (MP.proofM s))=Z):
    Point grow (UnifiedSource.leafM Z s d) i:=by
  apply oldSourcePoint grow Z s d i (.inl ⟨rfl,h⟩) (.inl rfl)
  · intro _;rw [tg];exact ⟨nL 0 7 (by decide),nL 0 9 (by decide)⟩
  · exact FullSource.frameMPPoint grow gg s i d h tg

theorem frameGen (grow:PR 1)(s i d:M)(h:UnifiedSource.Guard0 s d)(tg:F (G (MP.proofM s))=O):
    Point grow (UnifiedSource.leafM Z s d) i:=by
  apply oldSourcePoint grow Z s d i (.inl ⟨rfl,h⟩) (.inl rfl)
  · intro _;rw [tg];exact ⟨nL 1 7 (by decide),nL 1 9 (by decide)⟩
  · exact FullSource.genPoint grow s i d h tg

theorem frameMacro (grow:PR 1)(gg:GrowLaw (M:=M) grow)(m:SourceMacro)(s i d:M)(h:UnifiedSource.Guard0 s d)(tg:F (G (MP.proofM s))=lit m.sourceTag):
    Point grow (UnifiedSource.leafM Z s d) i:=by
  apply oldSourcePoint grow Z s d i (.inl ⟨rfl,h⟩) (.inl rfl)
  · intro _;rw [tg];cases m <;> constructor <;> apply nL <;> decide
  · have hi:=FullSource.macroFrameResult m s i d tg
    have hz:=FullSource.macroFrameResult m s Z d tg
    dsimp only at hi hz
    rw [hi.1,hi.2.1,hi.2.2,hz.1,hz.2.1,hz.2.2]
    exact FullSource.macroEntryLocalPoint grow gg m s i d h tg

theorem frameArithmetic (grow:PR 1)(gg:GrowLaw (M:=M) grow)(s i d:M)(h:UnifiedSource.Guard0 s d)
    (tg:F (G (MP.proofM s))=lit 8∨F (G (MP.proofM s))=lit 10∨F (G (MP.proofM s))=lit 11∨F (G (MP.proofM s))=lit 12∨F (G (MP.proofM s))=lit 13∨F (G (MP.proofM s))=lit 14∨F (G (MP.proofM s))=lit 15∨F (G (MP.proofM s))=lit 16∨F (G (MP.proofM s))=lit 17):
    Point grow (UnifiedSource.leafM Z s d) i:=by
  apply oldSourcePoint grow Z s d i (.inl ⟨rfl,h⟩) (.inl rfl)
  · intro _
    rcases tg with v|v|v|v|v|v|v|v|v <;> rw [v] <;> constructor <;> apply nL <;> decide
  · have hi:=FullSource.arithFrameResult s i d tg
    have hz:=FullSource.arithFrameResult s Z d tg
    dsimp only at hi hz
    rw [hi.1,hi.2.1,hi.2.2,hz.1,hz.2.1,hz.2.2]
    exact FullSource.arithmeticEntryLocalPoint grow gg s i d h tg

theorem frameInduction (grow:PR 1)(gg:GrowLaw (M:=M) grow)(s i d:M)(h:UnifiedSource.Guard0 s d)(tg:F (G (MP.proofM s))=lit 18):
    Point grow (UnifiedSource.leafM Z s d) i:=by
  apply oldSourcePoint grow Z s d i (.inl ⟨rfl,h⟩) (.inl rfl)
  · intro _;rw [tg];exact ⟨nL 18 7 (by decide),nL 18 9 (by decide)⟩
  · have hi:=FullSource.inductionFrameResult s i d tg
    have hz:=FullSource.inductionFrameResult s Z d tg
    dsimp only at hi hz
    rw [hi.1,hi.2.1,hi.2.2,hz.1,hz.2.1,hz.2.2]
    exact FullSource.inductionFrameLocalPoint grow gg s i d h tg

theorem mpLeafPoint (grow:PR 1)(gg:GrowLaw (M:=M) grow)(s i d:M)(h:UnifiedSource.Guard1 s d):
    Point grow (UnifiedSource.leafM O s d) i:=by
  apply oldSourcePoint grow O s d i (.inr (.inl ⟨rfl,h⟩)) (.inr (.inl rfl))
  · intro z;exact False.elim (nL 1 0 (by decide) z)
  · exact FullSource.mpPoint grow gg s i d h
end PALogic.Spec.PA.Signed.Preproof.CompleteSource
