import OrdinalAnalysisAdaptersPAClockReflection436.PairedProperResource
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.PairedProper
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.PairedIdentity
open PALogic.Spec.PA.Signed.NormalizedIdentity (normalM pendingM viewM)
open PALogic.Spec.PA.Signed.Preproof (rtag)
open Aperture.PRA.LiteralDiagonal.Model
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable
private theorem nL (a b:Nat)(h:a≠b):(lit a:M)≠lit b:=fun e=>h (litInjective a b e)

/-- The actual count after a unary logical rule is independent of the
unused branch reply. In positive phase the original positive formula
is retained; in negative phase both actual principal views coincide. -/
theorem unaryAdvanceCountStable (q i j:M)(h:pairedValid q)
    (tag:F (pairRule (G q) i)=lit 2∨F (pairRule (G q) i)=lit 5):
    pairedCount (pairedAdvance q i)=pairedCount (pairedAdvance q j) := by
  have eq:=rawNonquantView q i j h (.inr tag)
  have nz:F (pairRule (G q) i)≠Z:=by
    rcases tag with t|t
    · rw [t]; exact nL 2 0 (by decide)
    · rw [t]; exact nL 5 0 (by decide)
  have nzj:F (pairRule (G q) j)≠Z:=fun z=>nz ((congrArg F eq).trans z)
  unfold pairedCount
  rw [pairedAdvanceRead,pairedAdvanceRead,sndPair,sndPair]
  rcases phaseCases q h with ph|ph
  · rw [pairNextPos _ _ ph nz,pairNextPos _ _ ph nzj,pairCountExact,pairCountExact]
    obtain ⟨pi,ai,_,_,_⟩:=pairNodeFields (O:M) (PairedIdentity.plusM (G q)) (minusM (G q))
      (consN (F (G (pairRule (G q) i))) (if F (pairRule (G q) i)=lit 2 then consN (G (G (pairRule (G q) i))) (Identity.seqM (G q)) else Identity.seqM (G q))) i
    obtain ⟨pj,aj,_,_,_⟩:=pairNodeFields (O:M) (PairedIdentity.plusM (G q)) (minusM (G q))
      (consN (F (G (pairRule (G q) j))) (if F (pairRule (G q) j)=lit 2 then consN (G (G (pairRule (G q) j))) (Identity.seqM (G q)) else Identity.seqM (G q))) j
    rw [pi,ai,pj,aj]
  · have no:F (pairRule (G q) i)≠O:=by
      rcases tag with t|t
      · rw [t];exact nL 2 1 (by decide)
      · rw [t];exact nL 5 1 (by decide)
    rw [pairNextNeg _ _ ph nz,pairNextNeg _ _ ph nzj]
    rw [←eq]
    simp only [ite_eq_right no]

/-- Selected finite ordinal target is independent of replies in every
live nonuniversal case, including both normalized disjunction steps. -/
theorem targetTailStable (s i j:M)(h:Valid s)(live:Live s i)
    (nonuniv:rtag (ruleM s i)≠lit 3):targetTail s i=targetTail s j := by
  have st:rtag (ruleM s i)=rtag (ruleM s j):=(stableSelected s i j h).1
  have tz:F (ruleM s i)=F (ruleM s j):=st
  rw [targetTailExact,targetTailExact,←tz]
  by_cases choice:F (ruleM s i)=O∨F (ruleM s i)=lit 4
  · rw [ite_eq_left choice,ite_eq_left choice,commonTailExact,commonTailExact,←tz]
  · rw [ite_eq_right choice,ite_eq_right choice]
    rcases casesValid s h with ⟨q,hq,rfl⟩|⟨q,k,hq,t,rfl⟩
    · have ni:F (pairRule (G q) i)≠Z:=(liveNormal q i).mp live
      have tagi:F (ruleM (normalM q) i)=F (pairRule (G q) i):=by rw [ruleNormal,ite_eq_right ni,viewM,fstPair]
      have eq:=rawTagStable (G q) i j
      have nj:F (pairRule (G q) j)≠Z:=fun z=>ni (eq.trans z)
      have no3:F (pairRule (G q) i)≠lit 3:=fun e=>nonuniv (tagi.trans e)
      have no4:F (pairRule (G q) i)≠lit 4:=fun e=>choice (.inr (tagi.trans e))
      have no1:F (pairRule (G q) i)≠O:=fun e=>choice (.inl (tagi.trans e))
      have tag:F (pairRule (G q) i)=lit 2∨F (pairRule (G q) i)=lit 5:=by
        rcases (pairedLocalRule q i hq.1 ni).2.2.1 with t|t|t|t|t
        · exact False.elim (no1 t)
        · exact .inl t
        · exact False.elim (no3 t)
        · exact False.elim (no4 t)
        · exact .inr t
      have no4j:F (pairRule (G q) j)≠lit 4:=fun e=>no4 (eq.trans e)
      have niK:nextKind (normalM q) i=Z:=by rw [nextKindNormal,ite_eq_right (fun e=>no4 e.1)]
      have njK:nextKind (normalM q) j=Z:=by rw [nextKindNormal,ite_eq_right (fun e=>no4j e.1)]
      rw [childTailExact,childTailExact,niK,njK,ite_eq_right (show (Z:M)≠O from fun e=>Equations.nz _ e.symm),ite_eq_right (show (Z:M)≠O from fun e=>Equations.nz _ e.symm),
          nextPayloadNormal,nextPayloadNormal,niK,njK,ite_eq_right (show (Z:M)≠O from fun e=>Equations.nz _ e.symm),ite_eq_right (show (Z:M)≠O from fun e=>Equations.nz _ e.symm),←eq]
      rcases tag with t|t
      · rw [ite_eq_left t,ite_eq_left t,tailPending,tailPending,unaryAdvanceCountStable q i j hq.1 (.inl t)]
      · rw [ite_eq_right (fun e=>nL 5 2 (by decide) (t.symm.trans e)),ite_eq_right (fun e=>nL 5 2 (by decide) (t.symm.trans e)),
            ite_eq_right no3,ite_eq_right no3,tailNormal,tailNormal,unaryAdvanceCountStable q i j hq.1 (.inr t)]
    · rw [childTailExact,childTailExact,nextKindPending,nextKindPending,ite_eq_right (show (Z:M)≠O from fun e=>Equations.nz _ e.symm),ite_eq_right (show (Z:M)≠O from fun e=>Equations.nz _ e.symm),
          nextPayloadPending,nextPayloadPending]
#print axioms targetTailStable
end PALogic.Spec.PA.Signed.PairedProper
