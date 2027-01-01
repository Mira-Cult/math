import OrdinalAnalysisAdaptersPAClockReflection436.FullSourceCapRead
import OrdinalAnalysisAdaptersPAClockReflection436.MacroEntryRank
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
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open Aperture.PRA.LiteralDiagonal.Model Aperture.PRA.LiteralDiagonal.StepDown
open Aperture.PRA.LiteralDiagonal.StepDown.SmallRank
open BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M:Type}[Ops M][Model M]
local notation "oneOrd"=>consN (Z:M) Z
private theorem nL (a b:Nat)(h:a≠b):(lit a:M)≠lit b:=fun e=>h (litInjective a b e)

theorem macroFields (m:SourceMacro)(s d:M):
    let p:=macroNodeM (macroIndex m) m s d
    at1 tag p=lit 7∧endM p=NormalizedMacro.endM m.rawFamily s∧ordM p=NormalizedMacro.rankM m.rawFamily s∧
      cutM p=Z∧accM p=Z:=by
  dsimp only
  rw [macroNodeExact]
  have f:=nodeFields (lit 7:M) (NormalizedMacro.endM m.rawFamily s) (NormalizedMacro.rankM m.rawFamily s) Z Z (pairN (lit (macroIndex m)) s) d Z Z
  exact ⟨f.1,f.2.1,f.2.2.1,f.2.2.2.1,f.2.2.2.2.1⟩

theorem macroProper (m:SourceMacro)(s d:M)(h:NormalizedMacro.Valid m.rawFamily s):properCore leafCheckPR (macroNodeM (macroIndex m) m s d):=by
  have f:=macroFields m s d
  apply SourceLeaf.checkedLeafProper leafCheckPR _ f.1 (macroAdmitted m s d h)
  · rw [f.2.2.1];exact NormalizedMacro.rankValid _ _
  · rw [f.2.2.1];exact NormalizedMacro.rankLarge m s h
  · exact .inl f.2.2.2.2

open NormalizedMacro in
noncomputable def macroRawChild (m:SourceMacro)(s i d:M):M:=
  let a:=advance m.rawFamily s i
  if F a=Z then macroNodeM (macroIndex m) m (G a) d else
  if F a=O then UnifiedSource.leafM (lit 2) (G a) d else G a

open NormalizedMacro in
theorem macroRawProper (m:SourceMacro)(s i d:M)(h:Valid m.rawFamily s):
    properCore leafCheckPR (macroRawChild m s i d)∧
    ordM (macroRawChild m s i d)=outputRank m.rawFamily (advance m.rawFamily s i)∧
    Preproof.endM (macroRawChild m s i d)=outputEnd m.rawFamily (advance m.rawFamily s i):=by
  let a:=advance m.rawFamily s i
  have v:=advanceValid m.rawFamily m.law s i h
  change OutputValid m.rawFamily a at v
  unfold macroRawChild
  dsimp only
  rcases v with ⟨t,hv⟩|⟨t,hv⟩|⟨t,hv⟩
  · rw [ite_eq_left t]
    change properCore leafCheckPR (macroNodeM (macroIndex m) m (G a) d)∧ordM (macroNodeM (macroIndex m) m (G a) d)=outputRank m.rawFamily a∧Preproof.endM (macroNodeM (macroIndex m) m (G a) d)=outputEnd m.rawFamily a
    rw [←decodePair a,t,outputRankMacro,outputEndMacro]
    simp only [fstPair,sndPair]
    exact ⟨macroProper m _ d hv,(macroFields m _ d).2.2.1,(macroFields m _ d).2.1⟩
  · rw [ite_eq_right (show F a≠Z from fun e=>Equations.nz _ (t.symm.trans e)),ite_eq_left t]
    change properCore leafCheckPR (UnifiedSource.leafM (lit 2) (G a) d)∧ordM (UnifiedSource.leafM (lit 2) (G a) d)=outputRank m.rawFamily a∧Preproof.endM (UnifiedSource.leafM (lit 2) (G a) d)=outputEnd m.rawFamily a
    rw [←decodePair a,t,outputRankIdentity,outputEndIdentity]
    simp only [fstPair,sndPair]
    refine ⟨oldCore _ (UnifiedSource.leafProper _ _ _ (.inr (.inr (.inl ⟨rfl,hv⟩)))),?_,?_⟩
    · rw [(UnifiedSource.fields (lit 2) _ d).2.2.1];unfold UnifiedSource.ordOf
      simp [show (lit 2:M)≠Z from Equations.nz _,show (lit 2:M)≠O from nL 2 1 (by decide)]
    · rw [(UnifiedSource.fields (lit 2) _ d).2.1];unfold UnifiedSource.endOf
      simp [show (lit 2:M)≠Z from Equations.nz _,show (lit 2:M)≠O from nL 2 1 (by decide)]
  · rw [ite_eq_right (show F a≠Z from fun e=>Equations.nz _ (t.symm.trans e)),ite_eq_right (show F a≠O from fun e=>nL 2 1 (by decide) (t.symm.trans e))]
    change properCore leafCheckPR (G a)∧ordM (G a)=outputRank m.rawFamily a∧Preproof.endM (G a)=outputEnd m.rawFamily a
    rw [←decodePair a,t,outputRankResource,outputEndResource]
    simp only [fstPair,sndPair]
    exact ⟨hv leafCheckPR,True.intro,True.intro⟩

open NormalizedMacro in
theorem macroChildProper (m:SourceMacro)(s i d c:M)(h:Valid m.rawFamily s):
    let q:=SmallPadding.padM (macroRawChild m s i d) Z (commonTail m.rawFamily s i) Z (childTail m.rawFamily s i)
    properCore leafCheckPR q∧ordM q=equalRank m.rawFamily s i∧Preproof.endM q=nextEnd m.rawFamily s i∧
    ReceiptInfo (receiptM m.rawFamily s i) (rankM m.rawFamily s)
      (if tagM m.rawFamily s i=lit 4 then appendM (appendM (ordM q) oneOrd) oneOrd else appendM (ordM q) oneOrd) c:=by
  dsimp only
  have r:=macroRawProper m s i d h
  have e:=r.2.1.trans (outputRankExact _ m.law s i h)
  have pad:=SmallPadding.padProper leafCheckPR _ Z (commonTail m.rawFamily s i) Z (childTail m.rawFamily s i)
    r.1 e (.inr ⟨rfl,padBound _ m.law s i h⟩) (fun h=>False.elim (notLT _ h))
  have eq:=pad.2.1.trans (equalRankExact _ _ _).symm
  refine ⟨pad.1,eq,pad.2.2.1.trans (r.2.2.trans (nextEndExact _ _ _).symm),?_⟩
  rw [eq];exact stepReceipt m.rawFamily m.law s i c h

#print axioms macroProper
#print axioms macroChildProper
end PALogic.Spec.PA.Signed.Preproof.FullSource
