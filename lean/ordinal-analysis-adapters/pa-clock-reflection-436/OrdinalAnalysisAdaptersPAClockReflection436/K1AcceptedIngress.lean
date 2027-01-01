import OrdinalAnalysisAdaptersPAClockReflection436.K1SourceIngress
import OrdinalAnalysisAdaptersPAClockReflection436.SourceRowInversion
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.Identity
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.Packed.Course Aperture.PRA.Packed.WordIndex
open PALogic.Spec.PA.Signed PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck PALogic.Spec.PA.Certificate.NumericalCheck.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Aperture.PRA.Model M]
attribute [local instance] Classical.propDecidable
attribute [local irreducible] checkedPR formHeightPR formValidPR

/-- Invert the actual arbitrary-model accepted K1 source proof code,
not only a code constructed by the host. -/
theorem acceptedK1Read (d f:M)(h:VProof d f)(tag:F (G d)=lit 2):
    ∃ p q:M,VForm p∧VForm q∧G f=impN (G p) (impN (G q) (G p)) := by
  obtain ⟨hd,hr,hf⟩:=proofRead h
  let w:=G (G d)
  have dw:pairN (lit 2) w=G d:=by rw [←tag];exact decodePair _
  let s:=at1 (tablePR PALogic.Spec.PA.Certificate.NumericalCheck.step) (pairN (lit 2) w)
  have er:eval (rule 2) (vec (pairN (lit 2) w) s)=pairN (F d) (G f):=by
    dsimp [s];rw [←rawRowRuleModel 2 (by decide),dw,hr]
  have ok:eval (rule 2) (vec (pairN (lit 2) w) s)≠Z:=by
    intro z
    have e:=er.symm.trans z
    have e':=congrArg F e;rw [fstPair,fstZ] at e';exact hd e'
  let a:=raw (fld 0:PR 2)
  let b:=raw (fld 1:PR 2)
  change eval (checked 2 [formOK (fld 0),formOK (fld 1)] (constant 1) (imp a (imp b a))) (vec (pairN (lit 2) w) s)≠Z at ok
  obtain ⟨len,guards,row⟩:=checkedRawRead 2 2 w s _ _ _ ok
  obtain ⟨p,q,eq⟩:=wordLengthTwo w len
  have hp:at1 formValidPR p≠Z:=by
    have e:=guards (formOK (fld 0)) (by simp)
    rw [formOKModel,rawField,eq,wordGet] at e
    exact e
  have hq:at1 formValidPR q≠Z:=by
    have e:=guards (formOK (fld 1)) (by simp)
    rw [formOKModel,rawField,eq,wordGet] at e
    exact e
  have pv:=canonicalFormNonzero p hp
  have qv:=canonicalFormNonzero q hq
  have rr:at1 rows (G d)=pairN O (impN (G p) (impN (G q) (G p))):=by
    rw [←dw,eq]
    exact k1Row p q pv qv
  rw [hr] at rr
  have e:=congrArg G rr;rw [sndPair,sndPair] at e
  exact ⟨p,q,pv,qv,e⟩

theorem acceptedK1Ingress (d f m k:M)(h:VProof d f)(tag:F (G d)=lit 2):
    let s:=Preproof.at4 Preproof.seedPR d f m k
    Preproof.metadataAccept s∧identityAdmitted (k1Ingress s)∧
    (∃ p q tail:M,Preproof.endM s=consN (Signed.rawPos (impN p (impN q p))) tail∧
      seqM (k1Ingress s)=disjExtend (impN q p) (disjExtend (impN p (impN q p)) (Preproof.endM s))) := by
  obtain ⟨p,q,hp,hq,fr⟩:=acceptedK1Read d f h tag
  let s:=Preproof.at4 Preproof.seedPR d f m k
  have en:Preproof.endM s=consN (Signed.rawPos (impN (G p) (impN (G q) (G p)))) (absentRangeM m):=by
    change Preproof.endM (Preproof.at4 Preproof.seedPR d f m k)=_
    rw [(Preproof.seedFields d f m k).1,fr];rfl
  refine ⟨Preproof.seedMetadataAccept d f m k h,k1IngressValid _ _ _ _ en ((vFormIff _).mp hp).2,?_⟩
  exact ⟨G p,G q,absentRangeM m,en,(k1LocalPrefix _ _ _ _ en).2.2⟩
#print axioms acceptedK1Read
#print axioms acceptedK1Ingress
end PALogic.Spec.PA.Signed.Identity
