import OrdinalAnalysisAdaptersPAClockReflection436.PairedProperCap
import OrdinalAnalysisAdaptersPAClockReflection436.ProperRuleShape
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9000000
namespace PALogic.Spec.PA.Signed.PairedProper
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.PairedIdentity
open PALogic.Spec.PA.Signed.NormalizedIdentity (normalM pendingM originalP replyP modeP original reply mode normalFields pendingFields viewM)
open PALogic.Spec.PA.Signed.Preproof (rtag rprincipal rwitness rbranch branchOf branchOfExact PrincipalCase principalCases viewTagInvariant)
open Aperture.PRA.LiteralDiagonal.Model
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable
attribute [local irreducible] principalPR
private theorem litNe (a b:Nat)(h:a≠b):(lit a:M)≠lit b:=fun e=>h (litInjective a b e)

theorem pairPrincipalValid (q:M)(h:pairedValid q):signedValid (pairPrincipal (G q)):=by
  let d:=mateDecode (F q)
  have hv:d.Realizes (G q):=(mateRealizesExact _ _).mp h
  rw [pairPrincipalRead]
  rcases phaseCases q h with ph|ph
  · rw [ite_eq_left ph,hv.2.1];exact (validPos _).mpr (d.positiveValid hv.1)
  · rw [ite_eq_right (by rw [ph];exact Equations.nz _),hv.2.2.1];exact (validNeg _).mpr (d.negativeValid hv.1)

theorem pairRulePrincipal (p i:M):pairRule p i=principalM (pairPrincipal p) (pairWitness p i):=by
  unfold pairRule pairRulePR at2
  rw [twoE,chooseE,chooseE,oneE,oneE,Equations.proj,Equations.proj]
  simp only [positivePR,negativePR,pairE,constE,Equations.zero,oneE,Equations.proj]
  have e0:push p (push i Fin.elim0) 0=p:=rfl
  have e1:push p (push i Fin.elim0) 1=i:=rfl
  rw [e0,e1]
  change principalM (cond (Identity.phM p) (rawPos (PairedIdentity.plusM p)) (rawNeg (minusM p)))
    (cond (Identity.phM p) i (Identity.replyM p))=_
  rw [pairPrincipalRead,pairWitnessRead]
  by_cases z:Identity.phM p=Z <;> simp [z,condZ,condNZ]

theorem rawTagStable (p i j:M):F (pairRule p i)=F (pairRule p j):=by
  rw [pairRulePrincipal,pairRulePrincipal]
  exact viewTagInvariant _ _ _

private theorem nonquantView (A a b:M)(v:signedValid A)
    (tag:viewTag A a=O∨viewTag A a=lit 2∨viewTag A a=lit 5):
    principalM A a=principalM A b:=by
  have nz:viewTag A a≠Z:=by rcases tag with h|h|h <;> rw [h] <;> exact Equations.nz _
  have c:=principalCases A a v nz
  generalize e:viewTag A a=t at c tag
  cases c with
  | impPos x y=>rw [principalImpPos,principalImpPos]
  | impNeg x y=>rw [principalImpNeg,principalImpNeg]
  | notPos x=>rw [principalNegPos,principalNegPos]
  | notNeg x=>rw [principalNegNeg,principalNegNeg]
  | allPos x y=>rcases tag with h|h|h
                · exact False.elim (litNe 3 1 (by decide) h)
                · exact False.elim (litNe 3 2 (by decide) h)
                · exact False.elim (litNe 3 5 (by decide) h)
  | allNeg x y=>rcases tag with h|h|h
                · exact False.elim (litNe 4 1 (by decide) h)
                · exact False.elim (litNe 4 2 (by decide) h)
                · exact False.elim (litNe 4 5 (by decide) h)

theorem rawNonquantView (q i j:M)(h:pairedValid q)
    (tag:F (pairRule (G q) i)=O∨F (pairRule (G q) i)=lit 2∨F (pairRule (G q) i)=lit 5):
    pairRule (G q) i=pairRule (G q) j:=by
  rw [pairRulePrincipal,pairRulePrincipal]
  apply nonquantView _ _ _ (pairPrincipalValid q h)
  rw [pairRulePrincipal] at tag
  exact tag

theorem pairTerminalValid (s i:M)(h:Valid s)(z:F (ruleM s i)=Z):
    signedValid (rprincipal (ruleM s i)):=by
  rcases casesValid s h with ⟨q,hq,rfl⟩|⟨q,j,hq,t,rfl⟩
  · have stop:F (pairRule (G q) i)=Z:=by
      rw [ruleNormal] at z
      by_contra nz;rw [ite_eq_right nz,viewM,fstPair] at z;exact nz z
    rw [ruleNormal,ite_eq_left stop]
    change signedValid (F (G (viewM Z (pairTrueLiteral (G q) Z) Z Z)))
    rw [viewM,sndPair,fstPair]
    let d:=mateDecode (F q)
    have hv:d.Realizes (G q):=(mateRealizesExact _ _).mp hq.1
    obtain ⟨_,_,_,sign⟩:=mateTerminal d _ i Z hv stop
    rcases sign with ⟨e,_⟩|⟨e,_⟩
    · rw [e,hv.2.1];exact (validPos _).mpr (d.positiveValid hv.1)
    · rw [e,hv.2.2.1];exact (validNeg _).mpr (d.negativeValid hv.1)
  · rw [rulePending,viewM,fstPair] at z
    exact False.elim (Equations.nz _ z)

/-- The usual proper-rule shape, stated independently of a particular
outer metadata checker, which supplies the identical end word. -/
theorem liveShape (s i:M)(h:Valid s)(live:Live s i):
    let r:=ruleM s i
    let t:=rtag r
    let A:=rprincipal r
    let w:=rwitness r
    let b:=rbranch r
    signedValid A ∧ member A (endM s) ∧ viewTag A Z=t ∧
    (if t=O then b=branchOf A i
     else if t=lit 2 then b=viewLeft A Z∨b=viewRight A Z
     else if t=lit 3 then w=i∧b=viewLeft A i
     else if t=lit 4 then b=cond i (pairN (lit 2) w) (viewLeft A w)
     else if t=lit 5 then b=viewLeft A Z else False):=by
  have loc:=stepLocal s i h live
  rcases casesValid s h with ⟨q,hq,rfl⟩|⟨q,j,hq,t,rfl⟩
  · have nz:F (pairRule (G q) i)≠Z:=(liveNormal q i).mp live
    have valid:=pairPrincipalValid q hq.1
    have pt:viewTag (pairPrincipal (G q)) Z=F (pairRule (G q) i):=by
      rw [pairRulePrincipal];exact viewTagInvariant _ _ _
    dsimp only
    rw [ruleNormal,ite_eq_right nz]
    simp only [rtag,rprincipal,rwitness,rbranch,viewM,fstPair,sndPair]
    refine ⟨valid,?_,pt,?_⟩
    · rw [endNormal];exact (pairedLocalRule q i hq.1 nz).1
    · have noKind (h:F (pairRule (G q) i)≠lit 4):nextKind (normalM q) i≠O:=by
        rw [nextKindNormal,ite_eq_right (fun e=>h e.1)]
        exact fun e=>Equations.nz _ e.symm
      rcases (pairedLocalRule q i hq.1 nz).2.2.1 with one|two|three|four|five
      · have nk:=noKind (by rw [one];exact litNe 1 4 (by decide))
        rw [ite_eq_left one,ite_eq_right nk,rawBranch,ite_eq_left one,branchOfExact,viewTagInvariant _ i Z,pt,ite_eq_left one]
        have r:=nonquantView _ (pairWitness (G q) i) i valid (.inl (by rw [viewTagInvariant _ _ Z,pt];exact one))
        have eq:pairRule (G q) i=principalM (pairPrincipal (G q)) i:=(pairRulePrincipal _ _).trans r
        rw [eq]
        rfl
      · have nk:=noKind (by rw [two];exact litNe 2 4 (by decide))
        rw [ite_eq_right nk,ite_eq_right (by rw [two];exact litNe 2 1 (by decide)),ite_eq_left two,rawBranch,ite_eq_right (by rw [two];exact litNe 2 1 (by decide))]
        have r:=nonquantView _ (pairWitness (G q) i) Z valid (.inr (.inl (by rw [viewTagInvariant _ _ Z,pt];exact two)))
        exact .inl (congrArg (fun p=>F (G p)) ((pairRulePrincipal _ _).trans r))
      · have nk:=noKind (by rw [three];exact litNe 3 4 (by decide))
        rw [ite_eq_right nk,ite_eq_right (by rw [three];exact litNe 3 1 (by decide)),ite_eq_right (by rw [three];exact litNe 3 2 (by decide)),ite_eq_left three,rawBranch,ite_eq_right (by rw [three];exact litNe 3 1 (by decide))]
        have wi:pairWitness (G q) i=i:=by rw [pairWitnessRead,universalPhase q i hq.1 three,ite_eq_left rfl]
        refine ⟨wi,?_⟩
        rw [pairRulePrincipal,wi];rfl
      · rw [ite_eq_right (by rw [four];exact litNe 4 1 (by decide)),ite_eq_right (by rw [four];exact litNe 4 2 (by decide)),ite_eq_right (by rw [four];exact litNe 4 3 (by decide)),ite_eq_left four]
        by_cases z:i=Z
        · have k:nextKind (normalM q) i=O:=by rw [nextKindNormal,ite_eq_left ⟨four,z⟩]
          rw [ite_eq_left k,z,condZ]
        · have k:nextKind (normalM q) i=Z:=by rw [nextKindNormal,ite_eq_right (fun e=>z e.2)]
          rw [k,ite_eq_right (show (Z:M)≠O from fun e=>Equations.nz _ e.symm),rawBranch,ite_eq_right (by rw [four];exact litNe 4 1 (by decide)),condNZ z,pairRulePrincipal];rfl
      · have nk:=noKind (by rw [five];exact litNe 5 4 (by decide))
        rw [ite_eq_right nk,ite_eq_right (by rw [five];exact litNe 5 1 (by decide)),ite_eq_right (by rw [five];exact litNe 5 2 (by decide)),ite_eq_right (by rw [five];exact litNe 5 3 (by decide)),ite_eq_right (by rw [five];exact litNe 5 4 (by decide)),ite_eq_left five,rawBranch,ite_eq_right (by rw [five];exact litNe 5 1 (by decide))]
        have r:=nonquantView _ (pairWitness (G q) i) Z valid (.inr (.inr (by rw [viewTagInvariant _ _ Z,pt];exact five)))
        exact congrArg (fun p=>F (G p)) ((pairRulePrincipal _ _).trans r)
  · have valid:=pairPrincipalValid q hq.1
    have pt:viewTag (pairPrincipal (G q)) Z=lit 2:=by
      rw [←t,pairRulePrincipal];exact viewTagInvariant _ _ _
    dsimp only
    rw [rulePending]
    simp only [rtag,rprincipal,rwitness,rbranch,viewM,fstPair,sndPair]
    rw [ite_eq_right (show (lit 2:M)≠O from litNe 2 1 (by decide)),ite_true]
    refine ⟨valid,?_,pt,.inr ?_⟩
    · rw [endPending];exact (memberCons _ _ _).mpr (.inr (pairedLocalRule q j hq.1 (by rw [t];exact Equations.nz _)).1)
    · have r:=nonquantView _ (pairWitness (G q) j) Z valid (.inr (.inl (by rw [viewTagInvariant _ _ Z,pt])))
      exact congrArg (fun p=>G (G p)) ((pairRulePrincipal _ _).trans r)

#print axioms liveShape
end PALogic.Spec.PA.Signed.PairedProper
