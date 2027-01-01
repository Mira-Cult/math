import OrdinalAnalysisAdaptersPAClockReflection436.IdentityProofGuard
import OrdinalAnalysisAdaptersPAClockReflection436.PreproofIngress
import OrdinalAnalysisAdaptersPAModel436.PALeafProofConstructorModel
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.Identity
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable
attribute [local irreducible] principalPR
/-- Literal positive implication Tait rule: retain the whole sequent
and append both children of the disjunction. -/
def disjExtendPR :PR 2:=
  let r:=two principalPR (positivePR (.proj 0)) .zero
  prepend (lhsView r) (prepend (rhsView r) (.proj 1))
def disjExtend (a w:M):M:=at2 disjExtendPR a w
theorem disjExtendImp (a b w:M):disjExtend (pairN (lit 3) (pairN a b)) w=consN (Signed.rawNeg a) (consN (Signed.rawPos b) w) := by
  unfold disjExtend disjExtendPR at2 prepend
  simp only [incE,pairE,lhsView,rhsView,oneE,twoE,Equations.proj,fE,gE,Equations.zero,positivePR]
  change consN (F (G (principalM (Signed.rawPos (pairN (lit 3) (pairN a b))) Z))) (consN (G (G (principalM (Signed.rawPos (pairN (lit 3) (pairN a b))) Z))) w)=_
  rw [principalImpPos,Signed.pv,sndPair,fstPair,sndPair]
/-- Source seed ingress for the actual Hilbert k1 axiom certificate:
P→(Q→P). It reads the original sequent's first raw formula, applies
two cut-free disjunction introductions, and starts the genuine
identity proof of P with exactly the resulting side sequent. -/
def k1IngressPR :PR 1:=
  let w:=Preproof.endP
  let a:=one second (hd w)
  let p:=one first (one second a)
  let b:=one second (one second a)
  let w1:=two disjExtendPR a w
  let w2:=two disjExtendPR b w1
  node .zero p w2 .zero
def k1Ingress (s:M):M:=at1 k1IngressPR s
theorem k1IngressExact (s p q tail:M)(h:Preproof.endM s=consN (Signed.rawPos (impN p (impN q p))) tail):
    k1Ingress s=nodeM Z p (consN (Signed.rawNeg q) (consN (Signed.rawPos p)
      (consN (Signed.rawNeg p) (consN (Signed.rawPos (impN q p)) (Preproof.endM s))))) Z := by
  unfold k1Ingress k1IngressPR at1
  simp only [nodeExact,Equations.zero,oneE,twoE,fE,gE,headE]
  change nodeM Z (F (G (G (head (Preproof.endM s))))) (disjExtend (G (G (G (head (Preproof.endM s))))) (disjExtend (G (head (Preproof.endM s))) (Preproof.endM s))) Z=_
  rw [h,headCons,Signed.rawPos,sndPair]
  rw [show G (impN p (impN q p))=pairN p (impN q p) from sndPair _ _,fstPair,sndPair]
  rw [disjExtendImp,disjExtendImp]
theorem k1IngressValid (s p q tail:M)(h:Preproof.endM s=consN (Signed.rawPos (impN p (impN q p))) tail)
    (hp:at1 formHeightPR p≠Z):identityAdmitted (k1Ingress s) := by
  apply (identityAdmittedExact _).mpr
  rw [k1IngressExact s p q tail h]
  obtain ⟨ph,fo,se,re⟩:=nodeFields (Z:M) p (consN (Signed.rawNeg q) (consN (Signed.rawPos p)
      (consN (Signed.rawNeg p) (consN (Signed.rawPos (impN q p)) (Preproof.endM s))))) Z
  unfold validIdentity
  rw [ph,fo,se]
  exact ⟨hp,memberTail _ _ _ (memberHead _ _),memberTail _ _ _ (memberTail _ _ _ (memberHead _ _)),.inl rfl,fun e=>False.elim (Equations.nz _ e.symm)⟩

/-- The two finite prefix moves are genuine positive implication rule
steps; their principals are in the current sequents, and the final
identity state has exactly the final premise (no oracle, no cut). -/
theorem k1LocalPrefix (s p q tail:M)(h:Preproof.endM s=consN (Signed.rawPos (impN p (impN q p))) tail):
    member (Signed.rawPos (impN p (impN q p))) (Preproof.endM s)∧
    member (Signed.rawPos (impN q p)) (disjExtend (impN p (impN q p)) (Preproof.endM s))∧
    seqM (k1Ingress s)=disjExtend (impN q p) (disjExtend (impN p (impN q p)) (Preproof.endM s)) := by
  refine ⟨by rw [h];exact memberHead _ _,?_,?_⟩
  · rw [disjExtendImp];exact memberTail _ _ _ (memberHead _ _)
  · rw [k1IngressExact s p q tail h,disjExtendImp,disjExtendImp]
    exact (nodeFields _ _ _ _).2.2.1

/-- Exact instance of the original canonical Hilbert k1 checker, raw
metadata seed and actual cut-free identity ingress, in every PRA model.
Other source proof rules (including induction and cut elimination)
are additional work. -/
theorem actualK1Ingress (p q m k:M)(hp:VForm p)(hq:VForm q):
    let d:=at2 (k1Proof (.proj 0) (.proj 1)) p q
    let f:=at2 (mkImp (.proj 0) (mkImp (.proj 1) (.proj 0))) p q
    let s:=Preproof.at4 Preproof.seedPR d f m k
    Preproof.metadataAccept s∧identityAdmitted (k1Ingress s)∧
    (∃ tail:M,Preproof.endM s=consN (Signed.rawPos (impN (G p) (impN (G q) (G p)))) tail∧
      seqM (k1Ingress s)=disjExtend (impN (G q) (G p)) (disjExtend (impN (G p) (impN (G q) (G p))) (Preproof.endM s))) := by
  dsimp only
  let v:=push p (push q Fin.elim0)
  have vp:eval (PR.proj 0) v=p:=by rw [Equations.proj];rfl
  have vq:eval (PR.proj 1) v=q:=by rw [Equations.proj];rfl
  have hd:=k1ProofValid (.proj 0) (.proj 1) v (vp.symm ▸ hp) (vq.symm ▸ hq)
  let d:=at2 (k1Proof (.proj 0) (.proj 1)) p q
  let f:=at2 (mkImp (.proj 0) (mkImp (.proj 1) (.proj 0))) p q
  let s:=Preproof.at4 Preproof.seedPR d f m k
  have met:Preproof.metadataAccept s:=Preproof.seedMetadataAccept d f m k hd
  have fr:G f=impN (G p) (impN (G q) (G p)):=by
    change G (eval (mkImp (.proj 0) (mkImp (.proj 1) (.proj 0))) v)=_
    rw [rawImp,rawImp,vp,vq]
  have en:Preproof.endM s=consN (Signed.rawPos (impN (G p) (impN (G q) (G p)))) (absentRangeM m):=by
    change Preproof.endM (Preproof.at4 Preproof.seedPR d f m k)=_
    rw [(Preproof.seedFields d f m k).1,fr];rfl
  refine ⟨met,k1IngressValid _ _ _ _ en ((vFormIff _).mp hp).2,?_⟩
  exact ⟨absentRangeM m,en,(k1LocalPrefix _ _ _ _ en).2.2⟩
#print axioms k1LocalPrefix
#print axioms actualK1Ingress
end PALogic.Spec.PA.Signed.Identity
