import OrdinalAnalysisAdaptersPAClockReflection436.PairedProperValid
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9000000
namespace PALogic.Spec.PA.Signed.PairedProper
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.PairedIdentity
open PALogic.Spec.PA.Signed.Preproof (unaryIntro pairIntro subSeq)
open PALogic.Spec.PA.Signed.NormalizedIdentity (normalM pendingM originalP replyP modeP original reply mode normalFields pendingFields viewM)
open Aperture.PRA.LiteralDiagonal.Model
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable
attribute [local irreducible] principalPR
private theorem litNe (a b:Nat)(h:a≠b):(lit a:M)≠lit b:=fun e=>h (litInjective a b e)

def nextEndPR :PR 2:=eqIf nextKindPR (constant 1) (one Preproof.endP nextPayloadPR) (one endPR nextPayloadPR)
def nextEnd (s i:M):M:=at2 nextEndPR s i
theorem nextEndExact (s i:M):nextEnd s i=if nextKind s i=O then Preproof.endM (nextPayload s i) else endM (nextPayload s i):=by
  unfold nextEnd nextEndPR at2
  simp only [eqIfE',constE,oneE];rfl

theorem nextKindCases (s i:M)(h:Valid s):nextKind s i=Z∨nextKind s i=O:=by
  rcases casesValid s h with ⟨q,hq,rfl⟩|⟨q,j,hq,t,rfl⟩
  · rw [nextKindNormal]
    split
    · exact .inr rfl
    · exact .inl rfl
  · exact .inl (nextKindPending q j i)

theorem nextRawEnd (q i:M)(h:pairedValid q)(nz:F (pairRule (G q) i)≠Z):
    Identity.seqM (G (pairedAdvance q i))=
      if F (pairRule (G q) i)=lit 2 then
        consN (F (G (pairRule (G q) i))) (consN (G (G (pairRule (G q) i))) (Identity.seqM (G q)))
      else consN (rawBranch (G q) i) (Identity.seqM (G q)):=by
  exact (pairedLocalRule q i h nz).2.2.2

/-- Literal resource premise has precisely the selected positive
membership and the retained absence of its original universal reply. -/
theorem resourceLocal (q i:M)(h:admitted q)(kind:nextKind (normalM q) i=O):
    unaryIntro (pairN (lit 2) (pairWitness (G q) i)) (Identity.seqM (G q)) (nextEnd (normalM q) i):=by
  have k:=kind;rw [nextKindNormal] at k
  have tag:F (pairRule (G q) i)=lit 4∧i=Z:=by
    by_contra no;rw [ite_eq_right no] at k;exact Equations.nz _ k.symm
  obtain ⟨ph,all⟩:=existentialPhase q i h.1 tag.1
  have wit:pairWitness (G q) i=Identity.replyM (G q):=by rw [pairWitnessRead,ph,ite_eq_right (show (O:M)≠Z from Equations.nz _)]
  rw [nextEndExact,ite_eq_left kind,nextPayloadNormal,ite_eq_left kind,(ResourceIdentity.resourceLeafFields _).2.1,wit]
  intro a ha
  rw [memberCons,memberCons] at ha
  rcases ha with e|e|bad
  · exact (memberCons _ _ _).mpr (.inl e)
  · exact (memberCons _ _ _).mpr (.inr (e ▸ h.2 ph all))
  · exact False.elim (memberZero _ bad)

/-- Sequent contract for the actual normalized paired source, including
the two separate disjunction steps and the selected resource premise. -/
theorem stepLocal (s i:M)(h:Valid s)(live:Live s i):
    let v:=ruleM s i
    member (F (G v)) (endM s)∧
      (if F v=lit 3 then pairIntro (G (G (G v))) (absent (F (G (G v)))) (endM s) (nextEnd s i)
       else unaryIntro (G (G (G v))) (endM s) (nextEnd s i)):=by
  rcases casesValid s h with ⟨q,hq,rfl⟩|⟨q,j,hq,t,rfl⟩
  · have nz:F (pairRule (G q) i)≠Z:=(liveNormal q i).mp live
    have loc:=pairedLocalRule q i hq.1 nz
    dsimp only
    rw [ruleNormal,ite_eq_right nz,endNormal]
    simp only [viewM,fstPair,sndPair]
    refine ⟨loc.1,?_⟩
    rcases nextKindCases (normalM q) i h with zero|one
    · have no:nextKind (normalM q) i≠O:=by rw [zero];exact fun e=>Equations.nz _ e.symm
      rw [ite_eq_right no,nextEndExact,ite_eq_right no,nextPayloadNormal,ite_eq_right no]
      by_cases two:F (pairRule (G q) i)=lit 2
      · rw [ite_eq_left two,ite_eq_right (by rw [two];exact litNe 2 3 (by decide)),endPending,rawBranch,ite_eq_right (by rw [two];exact litNe 2 1 (by decide))]
        exact fun _ ha=>ha
      · rw [ite_eq_right two]
        by_cases three:F (pairRule (G q) i)=lit 3
        · rw [ite_eq_left three,ite_eq_left three,endNormal,(markerFields _ _).2.2.2.2.1,nextRawEnd _ _ hq.1 nz,ite_eq_right two]
          have ph:=universalPhase q i hq.1 three
          rw [pairWitnessRead,ph,ite_eq_left rfl]
          intro a ha
          rw [memberCons,memberCons] at ha ⊢
          rcases ha with e|e|e
          · exact .inr (.inl e)
          · exact .inl e
          · exact .inr (.inr e)
        · rw [ite_eq_right three,ite_eq_right three,endNormal,nextRawEnd _ _ hq.1 nz,ite_eq_right two]
          exact fun _ ha=>ha
    · have k:=one;rw [nextKindNormal] at k
      have ex:F (pairRule (G q) i)=lit 4∧i=Z:=by
        by_contra no;rw [ite_eq_right no] at k;exact Equations.nz _ k.symm
      rw [ite_eq_left one,ite_eq_right (by rw [ex.1];exact litNe 4 3 (by decide))]
      exact resourceLocal q i hq one
  · have nz:F (pairRule (G q) j)≠Z:=by rw [t];exact Equations.nz _
    have loc:=pairedLocalRule q j hq.1 nz
    dsimp only
    rw [rulePending]
    simp only [viewM,sndPair,fstPair]
    rw [endPending,nextEndExact,nextKindPending,
      ite_eq_right (show (Z:M)≠O from fun e=>Equations.nz _ e.symm),nextPayloadPending,endNormal,
      nextRawEnd _ _ hq.1 nz,ite_eq_left t,ite_eq_right (litNe 2 3 (by decide))]
    refine ⟨(memberCons _ _ _).mpr (.inr loc.1),?_⟩
    intro a ha
    rw [memberCons,memberCons] at ha ⊢
    rcases ha with e|e|e
    · exact .inr (.inl e)
    · exact .inl e
    · exact .inr (.inr e)

#print axioms stepLocal
end PALogic.Spec.PA.Signed.PairedProper
