import OrdinalAnalysisAdaptersPAClockReflection436.MPSourceTemplate
import OrdinalAnalysisAdaptersPAClockReflection436.InductionSourceIngress
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace PALogic.Spec.PA.Signed.MP
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open Aperture.PRA.LiteralDiagonal.Model
open BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Aperture.PRA.Model M]
attribute [local instance] Classical.propDecidable
def twice (n:M):M:=n⊕ₚn
def omegaRank (n:M):M:=copiesM n (consN Z Z) Z
theorem omegaRankStrict (i j:M)(h:i<ₚj):lessM (omegaRank i) (omegaRank j)=O := by
  unfold omegaRank
  have e:i⊕ₚ(j⊖ₚi)=j:=invSub _ _ (leTrans (leStep _) h)
  have d:j⊖ₚi≠Z:=by intro z;rw [z,addZ] at e;exact ltNe h e
  have s:appendM (copiesM i (consN Z Z) Z) (copiesM (j⊖ₚi) (consN Z Z) Z)=copiesM j (consN Z Z) Z:=by rw [appendCopiesSelf,addComm,e]
  rw [←s]
  nth_rewrite 1 [←appendRightZero (copiesM i (consN Z Z) Z)]
  apply appendLess
  rcases casesZS (j⊖ₚi) with z|⟨u,z⟩
  · contradiction
  · rw [z,copiesSucc];exact lessZeroLeft _ (Equations.nz _)
theorem omegaRankPositive (n:M):lessM (Identity.finiteOrdinal n) (omegaRank (S Z))=O := by
  unfold omegaRank
  rw [copiesSucc,copiesZero]
  exact Induction.finiteOrdinalBelowOmega n
theorem childHeightStrict (s:M)(h:VProof (proofM s) (formM s))(tag:F (G (proofM s))=Z):
    F (proofM (firstChild s))<ₚF (proofM s) ∧ F (proofM (secondChild s))<ₚF (proofM s) := by
  have hh:=acceptedMPMachine _ _ h tag
  dsimp only at hh
  have em:=hh.2.2.2.2.2.1
  rw [firstChildExact,secondChildExact]
  rw [(frameFields _ _ _ _).1,(frameFields _ _ _ _).1,em]
  unfold mmax
  split
  · rename_i lt
    exact ⟨leTrans lt (leStep _),leR _⟩
  · rename_i le
    exact ⟨leR _,leSucc ((leOrLt _ _).resolve_right le)⟩

/-- Actual literal CNF label of every MP template mode. Source handoff has
the same root label as the corresponding original source child. -/
def twiceHeightPR :PR 1:=add (one first proofP) (one first proofP)
def sourceOrdPR :PR 1:=three Aperture.PRA.LiteralDiagonal.copiesPR (inc twiceHeightPR) (inc (pair .zero .zero)) .zero
def pendingOrdPR :PR 1:=three Aperture.PRA.LiteralDiagonal.copiesPR twiceHeightPR (inc (pair .zero .zero)) .zero
def conjCountPR :PR 1:=
  let p:=one logicalSizePR pRawPR
  let q:=one logicalSizePR qRawPR
  let t:=add p q
  inc (inc (add t t))
def ordPR :PR 1:=
  eqIf modeP (constant 1) (one pendingOrdPR payloadP)
    (eqIf modeP (constant 2) (one (one Identity.finiteOrdinalPR conjCountPR) payloadP)
      (eqIf modeP (constant 4) (one Identity.ordinalPR payloadP) (one sourceOrdPR payloadP)))
def ordM (p:M):M:=at1 ordPR p
def sourceOrd (s:M):M:=omegaRank (S (twice (F (proofM s))))
def pendingOrd (s:M):M:=omegaRank (twice (F (proofM s)))
def conjCount (s:M):M:=S (S (twice (at1 logicalSizePR (pRaw s)⊕ₚat1 logicalSizePR (qRaw s))))
theorem sourceOrdExact (s:M):at1 sourceOrdPR s=sourceOrd s := by
  unfold sourceOrdPR twiceHeightPR sourceOrd omegaRank twice at1
  simp only [Aperture.PRA.Packed.Parametric.threeEActual,incE,addE,oneE,fE,constE,Equations.zero,pairE,incE]
  rfl
theorem pendingOrdExact (s:M):at1 pendingOrdPR s=pendingOrd s := by
  unfold pendingOrdPR twiceHeightPR pendingOrd omegaRank twice at1
  simp only [Aperture.PRA.Packed.Parametric.threeEActual,addE,oneE,fE,constE,Equations.zero,pairE,incE]
  rfl
theorem conjCountExact (s:M):at1 conjCountPR s=conjCount s := by
  unfold conjCountPR conjCount twice at1
  simp only [incE,addE,oneE]
  rfl
theorem ordExact (p:M):ordM p=if modeM p=lit 1 then pendingOrd (payloadM p)
    else if modeM p=lit 2 then Identity.finiteOrdinal (conjCount (payloadM p))
    else if modeM p=lit 4 then Identity.ordinalM (payloadM p) else sourceOrd (payloadM p) := by
  unfold ordM ordPR at1
  simp only [eqIfE',oneE,constE]
  change (if modeM p=lit 1 then at1 pendingOrdPR (payloadM p)
    else if modeM p=lit 2 then at1 (one Identity.finiteOrdinalPR conjCountPR) (payloadM p)
    else if modeM p=lit 4 then Identity.ordinalM (payloadM p) else at1 sourceOrdPR (payloadM p))=_
  have e:at1 (one Identity.finiteOrdinalPR conjCountPR) (payloadM p)=Identity.finiteOrdinal (conjCount (payloadM p)):=by
    unfold at1;rw [oneE];change Identity.finiteOrdinal (at1 conjCountPR (payloadM p))=_;rw [conjCountExact]
  rw [pendingOrdExact,e,sourceOrdExact]
private theorem small (n:Nat)(h:n≠0):(lit n:M)≠Z := by
  cases n with
  |zero=>contradiction
  |succ n=>exact Equations.nz _
private theorem litNe (a b:Nat)(h:a≠b):(lit a:M)≠lit b:=fun e=>h (litInjective a b e)
theorem sourceLabel (s:M):ordM (pairN (lit 3) s)=sourceOrd s:=by
  rw [ordExact,show modeM (pairN (lit 3:M) s)=lit 3 from fstPair _ _,show payloadM (pairN (lit 3:M) s)=s from sndPair _ _]
  rw [ite_eq_right (litNe 3 1 (by decide)),ite_eq_right (litNe 3 2 (by decide)),ite_eq_right (litNe 3 4 (by decide))]
theorem rootLabel (s:M):ordM (pairN Z s)=sourceOrd s:=by
  rw [ordExact,show modeM (pairN Z s)=Z from fstPair _ _,show payloadM (pairN Z s)=s from sndPair _ _]
  rw [ite_eq_right (Ne.symm (small 1 (by decide))),ite_eq_right (Ne.symm (small 2 (by decide))),ite_eq_right (Ne.symm (small 4 (by decide)))]
theorem pendingLabel (s:M):ordM (pairN (lit 1) s)=pendingOrd s:=by
  rw [ordExact,show modeM (pairN (lit 1:M) s)=lit 1 from fstPair _ _,show payloadM (pairN (lit 1:M) s)=s from sndPair _ _,ite_eq_left rfl]
theorem conjLabel (s:M):ordM (pairN (lit 2) s)=Identity.finiteOrdinal (conjCount s):=by
  rw [ordExact,show modeM (pairN (lit 2:M) s)=lit 2 from fstPair _ _,show payloadM (pairN (lit 2:M) s)=s from sndPair _ _,ite_eq_right (litNe 2 1 (by decide)),ite_eq_left rfl]
theorem identityLabel (p:M):ordM (pairN (lit 4) p)=Identity.ordinalM p:=by
  rw [ordExact,show modeM (pairN (lit 4:M) p)=lit 4 from fstPair _ _,show payloadM (pairN (lit 4:M) p)=p from sndPair _ _,ite_eq_right (litNe 4 1 (by decide)),ite_eq_right (litNe 4 2 (by decide)),ite_eq_left rfl]
theorem twiceHeight (i j:M)(h:i<ₚj):S (twice i)<ₚtwice j := by
  unfold twice
  have e:=leTrans (leAddRight h (S i)) (leAddLeft j h)
  change S (S (i⊕ₚi))≤ₚ j⊕ₚj
  simpa only [addS,addSucc] using e

theorem finiteBelowOmegaRank (n h:M)(hz:h≠Z):lessM (Identity.finiteOrdinal n) (omegaRank h)=O := by
  unfold omegaRank
  rcases casesZS h with z|⟨k,z⟩
  · contradiction
  · rw [z,copiesSucc,Identity.finiteOrdinalExact]
    rcases casesZS n with e|⟨u,e⟩
    · rw [e,copiesZero];exact lessZeroLeft _ (Equations.nz _)
    · rw [e,copiesSucc];exact headLower _ _ _ _ (lessZeroLeft _ (Equations.nz _))
theorem countBoundLeft (s w:M):Identity.countM (Identity.nodeM Z (pRaw s) w Z)<ₚconjCount s := by
  obtain ⟨a,b,c,d⟩:=Identity.nodeFields (Z:M) (pRaw s) w Z
  rw [Identity.countExact,a,b,ite_eq_left (show (Z:M)=Z from rfl)]
  unfold conjCount twice
  apply leSucc
  apply leSucc
  exact leTrans (leAddRight (leParts (at1 logicalSizePR (pRaw s)) (at1 logicalSizePR (qRaw s))) (at1 logicalSizePR (pRaw s))) (leAddLeft _ (leParts _ _))
theorem countBoundRight (s w:M):Identity.countM (Identity.nodeM Z (qRaw s) w Z)<ₚconjCount s := by
  obtain ⟨a,b,c,d⟩:=Identity.nodeFields (Z:M) (qRaw s) w Z
  rw [Identity.countExact,a,b,ite_eq_left (show (Z:M)=Z from rfl)]
  unfold conjCount twice
  apply leSucc
  apply leSucc
  exact leTrans (leAddRight (leParts' (at1 logicalSizePR (pRaw s)) (at1 logicalSizePR (qRaw s))) (at1 logicalSizePR (qRaw s))) (leAddLeft _ (leParts' _ _))
/-- Genuine strict CNF descent on all three MP decomposition modes.
At source/identity handoff the receiving own executor determines the next rule. -/
theorem sourceOrdinalStep (p i:M)(h:Valid p)(live:modeM p=Z∨modeM p=lit 1∨modeM p=lit 2):
    Valid (nextM p i)∧lessM (ordM (nextM p i)) (ordM p)=O := by
  refine ⟨sourceNextValid p i h,?_⟩
  cases h with
  |stage0 s h tag=>
    rw [nextExact,show modeM (pairN Z s)=Z from fstPair _ _,show payloadM (pairN Z s)=s from sndPair _ _,ite_eq_left (show (Z:M)=Z from rfl),rootLabel]
    by_cases z:i=Z
    · rw [ite_eq_left z, sourceLabel];unfold sourceOrd
      apply omegaRankStrict
      exact leTrans (twiceHeight _ _ (childHeightStrict s h tag).1) (leStep _)
    · rw [ite_eq_right z,pendingLabel];unfold pendingOrd sourceOrd
      exact omegaRankStrict _ _ (leR _)
  |stage1 s h tag=>
    rw [nextExact,show modeM (pairN O s)=O from fstPair _ _,show payloadM (pairN O s)=s from sndPair _ _,ite_eq_right (show (O:M)≠Z from Equations.nz _),ite_eq_left (show (O:M)=lit 1 from rfl)]
    have root:ordM (pairN O s)=pendingOrd s:=pendingLabel s
    rw [root]
    by_cases z:i=Z
    · rw [ite_eq_left z,sourceLabel];unfold pendingOrd sourceOrd
      exact omegaRankStrict _ _ (twiceHeight _ _ (childHeightStrict s h tag).2)
    · rw [ite_eq_right z,conjLabel];unfold pendingOrd
      apply finiteBelowOmegaRank
      have nz:= (proofRead h).1
      intro e
      have zero: F (proofM s)≤ₚZ:=e ▸ leParts (F (proofM s)) (F (proofM s))
      have eq:F (proofM s)=Z:=by unfold LEq at zero;rw [subZ] at zero;exact zero
      exact nz eq
  |stage2 s h tag=>
    rw [nextExact,show modeM (pairN (lit 2:M) s)=lit 2 from fstPair _ _,show payloadM (pairN (lit 2:M) s)=s from sndPair _ _,ite_eq_right (small 2 (by decide)),ite_eq_right (litNe 2 1 (by decide)),ite_eq_left rfl,conjLabel]
    by_cases z:i=Z
    · rw [ite_eq_left z,identityLabel,Identity.ordinalExact];exact Identity.finiteOrdinalStrict _ _ (countBoundLeft _ _)
    · rw [ite_eq_right z,identityLabel,Identity.ordinalExact];exact Identity.finiteOrdinalStrict _ _ (countBoundRight _ _)
  |source s h=>
    rw [show modeM (pairN (lit 3:M) s)=lit 3 from fstPair _ _] at live
    rcases live with a|a|a
    · exact False.elim (small 3 (by decide) a)
    · exact False.elim (litNe 3 1 (by decide) a)
    · exact False.elim (litNe 3 2 (by decide) a)
  |identity p h=>
    rw [show modeM (pairN (lit 4:M) p)=lit 4 from fstPair _ _] at live
    rcases live with a|a|a
    · exact False.elim (small 4 (by decide) a)
    · exact False.elim (litNe 4 1 (by decide) a)
    · exact False.elim (litNe 4 2 (by decide) a)
#print axioms sourceOrdinalStep
#print axioms omegaRankStrict
#print axioms childHeightStrict
#print axioms ordExact
#print axioms twiceHeight
end PALogic.Spec.PA.Signed.MP
