import OrdinalAnalysisAdaptersPAClockReflection436.K2K3Read
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace PALogic.Spec.PA.Signed.Identity
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable
attribute [local irreducible] principalPR

/-- The actual seed is read directly. The source formula is parsed by
its original raw pair projections, then the finite K2 prefix is run
with numerical branch choices in the three conjunctions. -/
def k2IngressPR :PR 4:=
  let w:=one Preproof.endP (.proj 0)
  let root:=one second (hd w)
  let A:=one first (one second root)
  let p:=one first (one second A)
  let QR:=one second (one second A)
  let q:=one first (one second QR)
  let r:=one second (one second QR)
  k2PrefixCore p q r w (.proj 1) (.proj 2) (.proj 3)

def k2Ingress (s i j l:M):M:=Preproof.at4 k2IngressPR s i j l

theorem k2IngressValid (s p q r tail i j l:M)
    (h:Preproof.endM s=consN (Signed.rawPos (impN (impN p (impN q r)) (impN (impN p q) (impN p r)))) tail)
    (hp:at1 formHeightPR p≠Z)(hq:at1 formHeightPR q≠Z)(hr:at1 formHeightPR r≠Z):identityAdmitted (k2Ingress s i j l):=by
  unfold k2Ingress k2IngressPR Preproof.at4
  apply k2PrefixCoreValid
  all_goals simp only [oneE,fE,gE,headE,Equations.proj]
  all_goals change at1 formHeightPR _≠Z
  all_goals rw [show at1 Preproof.endP (push s (push i (push j (push l Fin.elim0))) 0)=Preproof.endM s from rfl,h,headCons,rawPos,sndPair]
  all_goals simp only [impN,sndPair,fstPair]
  · exact hp
  · exact hq
  · exact hr

/-- Parse the actual signed K3 seed, then use the original K3 finite
prefix with a single numerical branch. -/
def k3IngressPR :PR 2:=
  let w:=one Preproof.endP (.proj 0)
  let root:=one second (hd w)
  let B:=one second (one second root)
  let p:=one first (one second B)
  let q:=one second (one second B)
  k3PrefixCore p q w (.proj 1)
def k3Ingress (s i:M):M:=at2 k3IngressPR s i

theorem k3IngressValid (s p q tail i:M)
    (h:Preproof.endM s=consN (Signed.rawPos (impN (impN (negN q) (negN p)) (impN p q))) tail)
    (hp:at1 formHeightPR p≠Z)(hq:at1 formHeightPR q≠Z):identityAdmitted (k3Ingress s i):=by
  unfold k3Ingress k3IngressPR at2
  apply k3PrefixCoreValid
  all_goals simp only [oneE,fE,gE,headE,Equations.proj]
  all_goals change at1 formHeightPR _≠Z
  all_goals rw [show at1 Preproof.endP (push s (push i Fin.elim0) 0)=Preproof.endM s from rfl,h,headCons,rawPos,sndPair]
  all_goals simp only [impN,sndPair,fstPair]
  · exact hp
  · exact hq

/-- Arbitrary-model acceptance of the original K2 source proof implies
metadata acceptance and actual cut-free ingress for every branch. -/
theorem acceptedK2Ingress (d f m k i j l:M)(h:VProof d f)(tag:F (G d)=lit 3):
    let s:=Preproof.at4 Preproof.seedPR d f m k
    Preproof.metadataAccept s∧identityAdmitted (k2Ingress s i j l):=by
  obtain ⟨p,q,r,hp,hq,hr,fr⟩:=acceptedK2Read d f h tag
  let s:=Preproof.at4 Preproof.seedPR d f m k
  have en:Preproof.endM s=consN (Signed.rawPos (impN (impN (G p) (impN (G q) (G r))) (impN (impN (G p) (G q)) (impN (G p) (G r))))) (absentRangeM m):=by
    change Preproof.endM (Preproof.at4 Preproof.seedPR d f m k)=_
    rw [(Preproof.seedFields d f m k).1,fr];rfl
  exact ⟨Preproof.seedMetadataAccept d f m k h,k2IngressValid _ _ _ _ _ _ _ _ en ((vFormIff _).mp hp).2 ((vFormIff _).mp hq).2 ((vFormIff _).mp hr).2⟩

theorem acceptedK3Ingress (d f m k i:M)(h:VProof d f)(tag:F (G d)=lit 4):
    let s:=Preproof.at4 Preproof.seedPR d f m k
    Preproof.metadataAccept s∧identityAdmitted (k3Ingress s i):=by
  obtain ⟨p,q,hp,hq,fr⟩:=acceptedK3Read d f h tag
  let s:=Preproof.at4 Preproof.seedPR d f m k
  have en:Preproof.endM s=consN (Signed.rawPos (impN (impN (negN (G q)) (negN (G p))) (impN (G p) (G q)))) (absentRangeM m):=by
    change Preproof.endM (Preproof.at4 Preproof.seedPR d f m k)=_
    rw [(Preproof.seedFields d f m k).1,fr];rfl
  exact ⟨Preproof.seedMetadataAccept d f m k h,k3IngressValid _ _ _ _ _ en ((vFormIff _).mp hp).2 ((vFormIff _).mp hq).2⟩
#print axioms acceptedK2Ingress
#print axioms acceptedK3Ingress
end PALogic.Spec.PA.Signed.Identity
