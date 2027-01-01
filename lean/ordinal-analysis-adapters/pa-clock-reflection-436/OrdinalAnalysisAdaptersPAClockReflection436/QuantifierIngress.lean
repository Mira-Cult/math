import OrdinalAnalysisAdaptersPAClockReflection436.QuantifierRead
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.Identity
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable
attribute [local irreducible] principalPR
/-- Source tag 5, exact raw seed and two numerical branch inputs. -/
def allDistIngressPR :PR 3:=
  let w:=one Preproof.endP (.proj 0)
  let root:=one second (hd w)
  let A:=one first (one second root)
  let x:=one first (one second A)
  let pq:=one second (one second A)
  let p:=one first (one second pq)
  let q:=one second (one second pq)
  allDistPrefixCore x p q w (.proj 1) (.proj 2)
def allDistIngress (s i j:M):M:=at3 allDistIngressPR s i j

theorem allDistIngressValid (s x p q tail i j:M)
    (h:Preproof.endM s=consN (Signed.rawPos (impN (allN x (impN p q)) (impN (allN x p) (allN x q)))) tail)
    (hp:at1 formHeightPR p≠Z)(hq:at1 formHeightPR q≠Z):identityAdmitted (allDistIngress s i j):=by
  unfold allDistIngress allDistIngressPR at3
  apply allDistPrefixCoreValid
  all_goals simp only [oneE,fE,gE,headE,Equations.proj]
  all_goals rw [show at1 Preproof.endP (push s (push i (push j Fin.elim0)) 0)=Preproof.endM s from rfl,h,headCons,rawPos,sndPair]
  all_goals simp only [impN,allN,sndPair,fstPair]
  · exact hp
  · exact hq

/-- Source tag 6, exact raw seed and universal reply. -/
def allVacuousIngressPR :PR 2:=
  let w:=one Preproof.endP (.proj 0)
  let root:=one second (hd w)
  let p:=one first (one second root)
  let C:=one second (one second root)
  let x:=one first (one second C)
  allVacuousPrefixCore x p w (.proj 1)
def allVacuousIngress (s i:M):M:=at2 allVacuousIngressPR s i

theorem allVacuousIngressValid (s x p tail i:M)
    (h:Preproof.endM s=consN (Signed.rawPos (impN p (allN x p))) tail)
    (hp:at1 formHeightPR p≠Z)(hf:at2 freePR p x=Z):identityAdmitted (allVacuousIngress s i):=by
  unfold allVacuousIngress allVacuousIngressPR at2
  apply allVacuousPrefixCoreValid
  all_goals simp only [oneE,fE,gE,headE,Equations.proj]
  all_goals rw [show at1 Preproof.endP (push s (push i Fin.elim0) 0)=Preproof.endM s from rfl,h,headCons,rawPos,sndPair]
  all_goals simp only [impN,allN,sndPair,fstPair]
  · exact hp
  · exact hf

theorem acceptedAllDistIngress (d f m k i j:M)(h:VProof d f)(tag:F (G d)=lit 5):
    let s:=Preproof.at4 Preproof.seedPR d f m k
    Preproof.metadataAccept s∧identityAdmitted (allDistIngress s i j):=by
  obtain ⟨x,p,q,hp,hq,fr⟩:=acceptedAllDistRead d f h tag
  let s:=Preproof.at4 Preproof.seedPR d f m k
  have en:Preproof.endM s=consN (Signed.rawPos (impN (allN x (impN (G p) (G q))) (impN (allN x (G p)) (allN x (G q))))) (absentRangeM m):=by
    change Preproof.endM (Preproof.at4 Preproof.seedPR d f m k)=_
    rw [(Preproof.seedFields d f m k).1,fr];rfl
  exact ⟨Preproof.seedMetadataAccept d f m k h,allDistIngressValid _ _ _ _ _ _ _ en ((vFormIff _).mp hp).2 ((vFormIff _).mp hq).2⟩

theorem acceptedAllVacuousIngress (d f m k i:M)(h:VProof d f)(tag:F (G d)=lit 6):
    let s:=Preproof.at4 Preproof.seedPR d f m k
    Preproof.metadataAccept s∧identityAdmitted (allVacuousIngress s i):=by
  obtain ⟨x,p,hp,hf,fr⟩:=acceptedAllVacuousRead d f h tag
  let s:=Preproof.at4 Preproof.seedPR d f m k
  have en:Preproof.endM s=consN (Signed.rawPos (impN (G p) (allN x (G p)))) (absentRangeM m):=by
    change Preproof.endM (Preproof.at4 Preproof.seedPR d f m k)=_
    rw [(Preproof.seedFields d f m k).1,fr];rfl
  exact ⟨Preproof.seedMetadataAccept d f m k h,allVacuousIngressValid _ _ _ _ _ en ((vFormIff _).mp hp).2 hf⟩
#print axioms acceptedAllDistIngress
#print axioms acceptedAllVacuousIngress
end PALogic.Spec.PA.Signed.Identity
