import OrdinalAnalysisAdaptersPAClockReflection436.PairedPrefixRankRoom
import OrdinalAnalysisAdaptersPAClockReflection436.PairedPrefixCap
import OrdinalAnalysisAdaptersPAClockReflection436.PairedPrefixBudget
import OrdinalAnalysisAdaptersPAClockReflection436.PairedPrefixFormShape
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1500000
namespace PALogic.Spec.PA.Signed.PairedPrefix
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Preproof
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open PALogic.Spec.PA.Signed.NormalizedIdentity (viewM)
open PALogic.Spec.PA.Signed.MacroPrefix (rawL rawR leftImp rightImp)
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open Aperture.PRA.LiteralDiagonal.Model Aperture.PRA.LiteralDiagonal.StepDown Aperture.PRA.LiteralDiagonal.StepDown.SmallRank
open BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable
attribute [local irreducible] formHeightPR termHeightPR
private theorem ln (a b:Nat)(h:a≠b):(lit a:M)≠lit b:=fun e=>h (litInjective a b e)

theorem terminalTruth (s i d:M)(h:Valid s d)(z:F (ruleM s i)=Z):
    member (rprincipal (ruleM s i)) (endM s)∧literalTruth (rprincipal (ruleM s i)):=by
  have e:tag (frame s)=lit 9∧stage s=lit 4∧F (eq9M (frame s))=Z:=by
    rcases prefixCases s d h with ⟨ht,t|t|t⟩|⟨ht,t|t|t|t|⟨t,zz⟩⟩
    · rw [ruleExact,ruleAt,t,ite_eq_left rfl,viewM,fstPair] at z;exact False.elim (ln 2 0 (by decide) z)
    · rw [ruleExact,ruleAt,t,ite_eq_right (show (O:M)≠Z from ln 1 0 (by decide)),ite_eq_left rfl,viewM,fstPair] at z;exact False.elim (ln 2 0 (by decide) z)
    · rw [ruleExact,ruleAt,t,ite_eq_right (show (lit 2:M)≠Z from ln 2 0 (by decide)),ite_eq_right (show (lit 2:M)≠O from ln 2 1 (by decide)),ite_eq_left rfl,ite_eq_left ht,viewM,fstPair] at z;exact False.elim (ln 4 0 (by decide) z)
    · rw [ruleExact,ruleAt,t,ite_eq_left rfl,viewM,fstPair] at z;exact False.elim (ln 2 0 (by decide) z)
    · rw [ruleExact,ruleAt,t,ite_eq_right (show (O:M)≠Z from ln 1 0 (by decide)),ite_eq_left rfl,viewM,fstPair] at z;exact False.elim (ln 2 0 (by decide) z)
    · rw [ruleExact,ruleAt,t,ite_eq_right (show (lit 2:M)≠Z from ln 2 0 (by decide)),ite_eq_right (show (lit 2:M)≠O from ln 2 1 (by decide)),ite_eq_left rfl,ite_eq_right (show tag (frame s)≠lit 7 from by rw [ht];exact ln 9 7 (by decide)),viewM,fstPair] at z;exact False.elim (ln 2 0 (by decide) z)
    · rw [ruleExact,ruleAt,t,ite_eq_right (show (lit 3:M)≠Z from ln 3 0 (by decide)),ite_eq_right (show (lit 3:M)≠O from ln 3 1 (by decide)),ite_eq_right (ln 3 2 (by decide)),ite_eq_left rfl,viewM,fstPair] at z;exact False.elim (ln 2 0 (by decide) z)
    · exact ⟨ht,t,zz⟩
  obtain ⟨ht,t,zz⟩:=e
  have q:=eq9False _ h.1 ht zz
  rw [ruleExact,ruleAt,t,ite_eq_right (show (lit 4:M)≠Z from ln 4 0 (by decide)),ite_eq_right (show (lit 4:M)≠O from ln 4 1 (by decide)),ite_eq_right (ln 4 2 (by decide)),ite_eq_right (ln 4 3 (by decide)),ite_eq_left rfl,rprincipal,viewM,sndPair,fstPair,q.1,endByStage s 4 (by decide) t]
  change member _ (w4 (frame s))∧_
  refine ⟨?_,(literalTruthRead _).mpr (.inr ⟨?_,(validNeg _).mpr (root9Shape _ h.1 ht).2.1,?_,?_⟩)⟩
  · rw [w4Exact _ h.1 ht,w2Exact _ h.1 (.inr ht)]
    exact memberTail _ _ _ (memberTail _ _ _ (memberHead _ _))
  · rw [rawNeg,fstPair];exact leR _
  · rw [rawNeg,sndPair,root9 _ h.1 ht,leftImp,eqN,fstPair];exact .inl rfl
  · rw [rawNeg,sndPair,fstPair,ite_eq_right q.2.2]

theorem stepReceipt (s i d k:M)(h:Valid s d)(live:Live s i):
    ReceiptInfo (receiptM s i) (rankM s)
      (if F (ruleM s i)=lit 4 then appendM (appendM (rank Z (targetTail s i)) (consN Z Z)) (consN Z Z)
       else appendM (rank Z (targetTail s i)) (consN Z Z)) k:=by
  have rect:rankM s=(if F (ruleM s i)=lit 4 then appendM (appendM (rank Z (targetTail s i)) (consN Z Z)) (consN Z Z) else appendM (rank Z (targetTail s i)) (consN Z Z)):=by
    rw [rankExact]
    rcases prefixCases s d h with ⟨ht,t|t|t⟩|⟨ht,t|t|t|t|⟨t,z⟩⟩
    · rw [(phase0Room s i t).2,ruleExact,ruleAt,t,ite_eq_left rfl,viewM,fstPair,ite_eq_right (ln 2 4 (by decide)),rankFiniteSucc]
    · rw [(phase1Room s i t).2,ruleExact,ruleAt,t,ite_eq_right (show (O:M)≠Z from ln 1 0 (by decide)),ite_eq_left rfl,viewM,fstPair,ite_eq_right (ln 2 4 (by decide)),rankFiniteSucc]
    · rw [(phase2SevenRoom s i t ht).2,ruleExact,ruleAt,t,ite_eq_right (show (lit 2:M)≠Z from ln 2 0 (by decide)),ite_eq_right (show (lit 2:M)≠O from ln 2 1 (by decide)),ite_eq_left rfl,ite_eq_left ht,viewM,fstPair,ite_eq_left rfl,rankFiniteSucc,rankFiniteSucc]
    · rw [(phase0Room s i t).2,ruleExact,ruleAt,t,ite_eq_left rfl,viewM,fstPair,ite_eq_right (ln 2 4 (by decide)),rankFiniteSucc]
    · rw [(phase1Room s i t).2,ruleExact,ruleAt,t,ite_eq_right (show (O:M)≠Z from ln 1 0 (by decide)),ite_eq_left rfl,viewM,fstPair,ite_eq_right (ln 2 4 (by decide)),rankFiniteSucc]
    · rw [(phase2NineRoom s i t ht).2,ruleExact,ruleAt,t,ite_eq_right (show (lit 2:M)≠Z from ln 2 0 (by decide)),ite_eq_right (show (lit 2:M)≠O from ln 2 1 (by decide)),ite_eq_left rfl,ite_eq_right (show tag (frame s)≠lit 7 from by rw [ht];exact ln 9 7 (by decide)),viewM,fstPair,ite_eq_right (ln 2 4 (by decide)),rankFiniteSucc]
    · rw [(phase3Room s i t ht).2,ruleExact,ruleAt,t,ite_eq_right (show (lit 3:M)≠Z from ln 3 0 (by decide)),ite_eq_right (show (lit 3:M)≠O from ln 3 1 (by decide)),ite_eq_right (ln 3 2 (by decide)),ite_eq_left rfl,viewM,fstPair,ite_eq_right (ln 2 4 (by decide)),rankFiniteSucc]
    · unfold Live at live
      rw [ruleExact,ruleAt,t,ite_eq_right (show (lit 4:M)≠Z from ln 4 0 (by decide)),ite_eq_right (show (lit 4:M)≠O from ln 4 1 (by decide)),ite_eq_right (ln 4 2 (by decide)),ite_eq_right (ln 4 3 (by decide)),ite_eq_left rfl,viewM,fstPair] at live
      exact False.elim (live rfl)
  rw [←rect,receiptExact]
  have p:=identityInfo _ (rankValid s)
  exact ⟨p.1,p.2.1,p.2.2.1,by rw [p.2.2.2];exact leZ _⟩

#print axioms terminalTruth
#print axioms stepReceipt
end PALogic.Spec.PA.Signed.PairedPrefix

namespace PALogic.Spec.PA.Signed.PairedPrefix
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Preproof
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open PALogic.Spec.PA.Signed.NormalizedIdentity (viewM)
open PALogic.Spec.PA.Signed.MacroPrefix (rawL rawR leftImp rightImp)
open Aperture.PRA.LiteralDiagonal.Model
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable

private theorem shapeTag2 (q i a b child:M)(h:signedValid (rawPos (impN a b)))
    (mem:member (rawPos (impN a b)) (Preproof.endM q))(br:child=rawNeg a∨child=rawPos b):
    Preproof.ruleShape q i (viewM (lit 2) (rawPos (impN a b)) Z child):=by
  unfold Preproof.ruleShape
  simp only [rtag,rprincipal,rwitness,rbranch,viewM,fstPair,sndPair]
  rw [ite_eq_right (show (lit 2:M)≠Z from ln 2 0 (by decide)),ite_eq_right (ln 2 7 (by decide)),ite_eq_right (ln 2 6 (by decide))]
  unfold logicalShape
  simp only [rtag,rprincipal,fstPair,sndPair]
  refine ⟨⟨h,mem,by rw [viewTag,principalImpPos,pv,fstPair]⟩,?_⟩
  rw [ite_eq_right (show (lit 2:M)≠O from ln 2 1 (by decide)),ite_true,viewLeft,viewRight,principalImpPos,pv,sndPair,fstPair,sndPair]
  exact br

private theorem shapeTag4 (q i x a w:M)(h:signedValid (rawNeg (allN x a)))
    (mem:member (rawNeg (allN x a)) (Preproof.endM q)):
    Preproof.ruleShape q i (viewM (lit 4) (rawNeg (allN x a)) w (if i=Z then pairN (lit 2) w else viewLeft (rawNeg (allN x a)) w)):=by
  unfold Preproof.ruleShape
  simp only [rtag,rprincipal,rwitness,rbranch,viewM,fstPair,sndPair]
  rw [ite_eq_right (show (lit 4:M)≠Z from ln 4 0 (by decide)),ite_eq_right (ln 4 7 (by decide)),ite_eq_right (ln 4 6 (by decide))]
  unfold logicalShape
  simp only [rtag,rprincipal,fstPair,sndPair]
  refine ⟨⟨h,mem,by rw [viewTag,principalAllNeg,pv,fstPair]⟩,?_⟩
  rw [ite_eq_right (show (lit 4:M)≠O from ln 4 1 (by decide)),ite_eq_right (ln 4 2 (by decide)),ite_eq_right (ln 4 3 (by decide)),ite_true]
  by_cases z:i=Z
  · rw [z,ite_eq_left rfl,condZ]
  · rw [ite_eq_right z,condNZ z]

theorem actualRuleShape (s i d p:M)(h:Valid s d)(ends:Preproof.endM p=endM s):
    Preproof.ruleShape p i (ruleM s i):=by
  by_cases z:F (ruleM s i)=Z
  · unfold ruleShape;dsimp only
    rw [ite_eq_left (show rtag (ruleM s i)=Z from z)]
    have tm:=terminalTruth s i d h z
    exact .inl ⟨ends.symm ▸ tm.1,tm.2⟩
  · have mem:member (rprincipal (ruleM s i)) (Preproof.endM p):=ends.symm ▸ (stepLocal s i d h z).1
    rcases prefixCases s d h with ⟨ht,t|t|t⟩|⟨ht,t|t|t|t|⟨t,zz⟩⟩
    · rw [ruleExact,ruleAt,t,ite_eq_left rfl,root7 _ h.1 ht,leftImp] at mem ⊢
      simp only [rprincipal,viewM,sndPair,fstPair] at mem
      apply shapeTag2 p i _ _ _ _ mem (.inl rfl)
      apply (validPos _).mpr
      rw [←root7 _ h.1 ht];exact (root7Shape _ h.1 ht).1
    · rw [ruleExact,ruleAt,t,ite_eq_right (show (O:M)≠Z from ln 1 0 (by decide)),ite_eq_left rfl,root7 _ h.1 ht,rightImp] at mem ⊢
      simp only [rprincipal,viewM,sndPair,fstPair] at mem
      apply shapeTag2 p i _ _ _ _ mem (.inr rfl)
      apply (validPos _).mpr
      rw [←root7 _ h.1 ht];exact (root7Shape _ h.1 ht).1
    · rw [ruleExact,ruleAt,t,ite_eq_right (show (lit 2:M)≠Z from ln 2 0 (by decide)),ite_eq_right (show (lit 2:M)≠O from ln 2 1 (by decide)),ite_eq_left rfl,ite_eq_left ht,root7 _ h.1 ht,leftImp] at mem ⊢
      simp only [rprincipal,viewM,sndPair,fstPair] at mem
      apply shapeTag4 p i _ _ _ _ mem
      apply (validNeg _).mpr
      have v:at1 formHeightPR (rawL (root (frame s)))≠Z:=(root7Shape _ h.1 ht).2.1
      rwa [root7 _ h.1 ht,leftImp] at v
    · rw [ruleExact,ruleAt,t,ite_eq_left rfl,root9 _ h.1 ht,leftImp] at mem ⊢
      simp only [rprincipal,viewM,sndPair,fstPair] at mem
      apply shapeTag2 p i _ _ _ _ mem (.inl rfl)
      apply (validPos _).mpr
      rw [←root9 _ h.1 ht];exact (root9Shape _ h.1 ht).1
    · rw [ruleExact,ruleAt,t,ite_eq_right (show (O:M)≠Z from ln 1 0 (by decide)),ite_eq_left rfl,root9 _ h.1 ht,rightImp] at mem ⊢
      simp only [rprincipal,viewM,sndPair,fstPair] at mem
      apply shapeTag2 p i _ _ _ _ mem (.inr rfl)
      apply (validPos _).mpr
      rw [←root9 _ h.1 ht];exact (root9Shape _ h.1 ht).1
    · rw [ruleExact,ruleAt,t,ite_eq_right (show (lit 2:M)≠Z from ln 2 0 (by decide)),ite_eq_right (show (lit 2:M)≠O from ln 2 1 (by decide)),ite_eq_left rfl,ite_eq_right (show tag (frame s)≠lit 7 from by rw [ht];exact ln 9 7 (by decide)),root9 _ h.1 ht,rightImp,leftImp] at mem ⊢
      simp only [rprincipal,viewM,sndPair,fstPair] at mem
      apply shapeTag2 p i _ _ _ _ mem (.inl rfl)
      apply (validPos _).mpr
      have v:at1 formHeightPR (rawR (root (frame s)))≠Z:=(root9Shape _ h.1 ht).2.2
      rwa [root9 _ h.1 ht,rightImp] at v
    · rw [ruleExact,ruleAt,t,ite_eq_right (show (lit 3:M)≠Z from ln 3 0 (by decide)),ite_eq_right (show (lit 3:M)≠O from ln 3 1 (by decide)),ite_eq_right (ln 3 2 (by decide)),ite_eq_left rfl,root9 _ h.1 ht,rightImp,rightImp] at mem ⊢
      simp only [rprincipal,viewM,sndPair,fstPair] at mem
      apply shapeTag2 p i _ _ _ _ mem (.inr rfl)
      apply (validPos _).mpr
      have v:at1 formHeightPR (rawR (root (frame s)))≠Z:=(root9Shape _ h.1 ht).2.2
      rwa [root9 _ h.1 ht,rightImp] at v
    · rw [ruleExact,ruleAt,t,ite_eq_right (show (lit 4:M)≠Z from ln 4 0 (by decide)),ite_eq_right (show (lit 4:M)≠O from ln 4 1 (by decide)),ite_eq_right (ln 4 2 (by decide)),ite_eq_right (ln 4 3 (by decide)),ite_eq_left rfl,viewM,fstPair] at z
      exact False.elim (z rfl)

#print axioms actualRuleShape
end PALogic.Spec.PA.Signed.PairedPrefix
namespace PALogic.Spec.PA.Signed.PairedPrefix
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Preproof
open PALogic.Spec.PA.Signed.NormalizedIdentity (viewM)
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable

/-- The actual prefix rules retain their principal and witness on
rereading a selected index. Only the two resource-existential premises
may differ. -/
theorem stableSelected (s i j:M):
    rtag (ruleM s i)=rtag (ruleM s j)∧
    (rtag (ruleM s i)≠Z → rtag (ruleM s i)≠lit 7 → rprincipal (ruleM s i)=rprincipal (ruleM s j))∧
    (rtag (ruleM s i)=lit 4 → rwitness (ruleM s i)=rwitness (ruleM s j))∧
    (rtag (ruleM s i)=lit 2∨rtag (ruleM s i)=lit 5 → rbranch (ruleM s i)=rbranch (ruleM s j)):=by
  rw [ruleExact,ruleExact]
  unfold ruleAt
  by_cases z:stage s=Z
  · rw [ite_eq_left z,ite_eq_left z];exact ⟨rfl,fun _ _=>rfl,fun _=>rfl,fun _=>rfl⟩
  · rw [ite_eq_right z,ite_eq_right z]
    by_cases o:stage s=O
    · rw [ite_eq_left o,ite_eq_left o];exact ⟨rfl,fun _ _=>rfl,fun _=>rfl,fun _=>rfl⟩
    · rw [ite_eq_right o,ite_eq_right o]
      by_cases t:stage s=lit 2
      · rw [ite_eq_left t,ite_eq_left t]
        by_cases h:tag (frame s)=lit 7
        · rw [ite_eq_left h,ite_eq_left h]
          simp only [rtag,rprincipal,rwitness,viewM,fstPair,sndPair]
          refine ⟨True.intro,fun _ _=>True.intro,fun _=>True.intro,?_⟩
          intro q;rcases q with q|q
          · exact False.elim (ln 4 2 (by decide) q)
          · exact False.elim (ln 4 5 (by decide) q)
        · rw [ite_eq_right h,ite_eq_right h];exact ⟨rfl,fun _ _=>rfl,fun _=>rfl,fun _=>rfl⟩
      · rw [ite_eq_right t,ite_eq_right t];exact ⟨rfl,fun _ _=>rfl,fun _=>rfl,fun _=>rfl⟩

theorem targetRoom (s i d:M)(h:Valid s d)(live:Live s i):childTail s i≤ₚtargetTail s i:=by
  rcases prefixCases s d h with ⟨ht,t|t|t⟩|⟨ht,t|t|t|t|⟨t,z⟩⟩
  · rw [(phase0Room s i t).1];exact leR _
  · rw [(phase1Room s i t).1];exact leR _
  · exact (phase2SevenRoom s i t ht).1
  · rw [(phase0Room s i t).1];exact leR _
  · rw [(phase1Room s i t).1];exact leR _
  · rw [(phase2NineRoom s i t ht).1];exact leR _
  · rw [(phase3Room s i t ht).1];exact leR _
  · unfold Live at live
    rw [ruleExact,ruleAt,t,ite_eq_right (show (lit 4:M)≠Z from ln 4 0 (by decide)),ite_eq_right (show (lit 4:M)≠O from ln 4 1 (by decide)),ite_eq_right (ln 4 2 (by decide)),ite_eq_right (ln 4 3 (by decide)),ite_eq_left rfl,viewM,fstPair] at live
    exact False.elim (live rfl)

#print axioms stableSelected
#print axioms targetRoom
end PALogic.Spec.PA.Signed.PairedPrefix
namespace PALogic.Spec.PA.Signed.PairedPrefix
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Preproof
open PALogic.Spec.PA.Signed.NormalizedIdentity (viewM)
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable

private theorem pfxSuccInj {a b:M}(e:S a=S b):a=b:=by
  have t:=congrArg P e
  rwa [predS,predS] at t

theorem targetTailStable (s i j d:M)(h:Valid s d)(live:Live s i):targetTail s i=targetTail s j:=by
  rcases prefixCases s d h with ⟨ht,t|t|t⟩|⟨ht,t|t|t|t|⟨t,z⟩⟩
  · exact pfxSuccInj ((phase0Room s i t).2.symm.trans (phase0Room s j t).2)
  · exact pfxSuccInj ((phase1Room s i t).2.symm.trans (phase1Room s j t).2)
  · exact pfxSuccInj (pfxSuccInj ((phase2SevenRoom s i t ht).2.symm.trans (phase2SevenRoom s j t ht).2))
  · exact pfxSuccInj ((phase0Room s i t).2.symm.trans (phase0Room s j t).2)
  · exact pfxSuccInj ((phase1Room s i t).2.symm.trans (phase1Room s j t).2)
  · exact pfxSuccInj ((phase2NineRoom s i t ht).2.symm.trans (phase2NineRoom s j t ht).2)
  · exact pfxSuccInj ((phase3Room s i t ht).2.symm.trans (phase3Room s j t ht).2)
  · unfold Live at live
    rw [ruleExact,ruleAt,t,ite_eq_right (show (lit 4:M)≠Z from ln 4 0 (by decide)),ite_eq_right (show (lit 4:M)≠O from ln 4 1 (by decide)),ite_eq_right (ln 4 2 (by decide)),ite_eq_right (ln 4 3 (by decide)),ite_eq_left rfl,viewM,fstPair] at live
    exact False.elim (live rfl)

theorem ruleTagCases (s i d:M)(_h:Valid s d):rtag (ruleM s i)=Z∨rtag (ruleM s i)=lit 2∨rtag (ruleM s i)=lit 4:=by
  rw [ruleExact]
  unfold ruleAt rtag
  split
  · rw [viewM,fstPair];exact .inr (.inl rfl)
  · split
    · rw [viewM,fstPair];exact .inr (.inl rfl)
    · split
      · split
        · rw [viewM,fstPair];exact .inr (.inr rfl)
        · rw [viewM,fstPair];exact .inr (.inl rfl)
      · split
        · rw [viewM,fstPair];exact .inr (.inl rfl)
        · split
          · rw [viewM,fstPair];exact .inl rfl
          · rw [fstZ];exact .inl rfl

theorem existentialWitnessCap (s i d:M)(_h:Valid s d)(ht:rtag (ruleM s i)=lit 4):rwitness (ruleM s i)≤ₚcap s:=by
  have c:tag (frame s)=lit 7 ∧ stage s=lit 2:=by
    rw [ruleExact] at ht
    unfold ruleAt rtag at ht
    split at ht
    · rw [viewM,fstPair] at ht;exact False.elim (ln 2 4 (by decide) ht)
    · split at ht
      · rw [viewM,fstPair] at ht;exact False.elim (ln 2 4 (by decide) ht)
      · split at ht
        · rename_i t
          split at ht
          · rename_i z;exact ⟨z,t⟩
          · rw [viewM,fstPair] at ht;exact False.elim (ln 2 4 (by decide) ht)
        · split at ht
          · rw [viewM,fstPair] at ht;exact False.elim (ln 2 4 (by decide) ht)
          · split at ht
            · rw [viewM,fstPair] at ht;exact False.elim (ln 0 4 (by decide) ht)
            · rw [fstZ] at ht;exact False.elim (ln 0 4 (by decide) ht)
  rw [ruleExact,ruleAt,c.2,ite_eq_right (show (lit 2:M)≠Z from ln 2 0 (by decide)),ite_eq_right (show (lit 2:M)≠O from ln 2 1 (by decide)),ite_eq_left rfl,ite_eq_left c.1,rwitness,viewM,sndPair,sndPair,fstPair]
  have b:=(capBounds s (cap s)).mp (leR _)
  rw [ite_eq_left c.1] at b
  exact b.2.2

#print axioms targetTailStable
#print axioms ruleTagCases
#print axioms existentialWitnessCap
end PALogic.Spec.PA.Signed.PairedPrefix
