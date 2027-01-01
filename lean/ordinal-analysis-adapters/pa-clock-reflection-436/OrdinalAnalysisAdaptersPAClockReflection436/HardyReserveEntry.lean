import OrdinalAnalysisAdaptersPAClockReflection436.HardyDoubleGrowth
import OrdinalAnalysisAdaptersPAClockReflection436.DynamicChallengeEntry
import OrdinalAnalysisAdaptersPAClockReflection436.StackUniformRank
import OrdinalAnalysisAdaptersPAClockReflection436.InductionSourceIngress
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false
namespace Aperture.PRA.LiteralDiagonal.StepDown.Dynamic
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.Packed.Rows Aperture.PRA.Packed.Course
open Aperture.PRA.LiteralDiagonal.Model
open BeeperPA.Ordinal.Coding BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Model
open PALogic.Spec.PA.NumericSyntax.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

theorem reverseAppend (r:M):∀ w:M,reverseM (appendM w r)=appendM (reverseM r) (reverseM w):=by
  refine strongQF (fun w:M=>reverseM (appendM w r)=appendM (reverseM r) (reverseM w)) (by pra_matrix) ?_
  intro w ih
  rcases splitWord w with z|⟨a,u,eq⟩
  · rw [z,appendZero,reverseZero,appendRightZero]
  · rw [eq,appendCons,reverseCons,ih u (eq ▸ consGrows _ _),reverseCons,appendAssoc]

theorem reverseReverse :∀ w:M,reverseM (reverseM w)=w:=by
  refine strongQF (fun w:M=>reverseM (reverseM w)=w) (by pra_matrix) ?_
  intro w ih
  rcases splitWord w with z|⟨a,u,eq⟩
  · rw [z,reverseZero,reverseZero]
  · rw [eq,reverseCons,reverseAppend,ih u (eq ▸ consGrows _ _),reverseCons,reverseZero,appendZero,appendCons,appendZero]

theorem rankSingletonState (s a:M)(h:rankM s=consN a Z):s=pairN (consN a Z) (G s):=by
  rw [rankExact] at h
  have r:=congrArg reverseM h
  rw [reverseReverse,reverseCons,reverseZero,appendZero] at r
  rw [←r,decodePair]

theorem runStateDomain (k s:M)(h:domainM (S k) (rankM s)=O):∀ t:M,domainM (S k) (rankM (runState t s))=O:=by
  apply Model.induction (fun t:M=>domainM (S k) (rankM (runState t s))=O) (by unfold domainM rankM;pra_matrix)
  · rw [runStateZero];exact h
  · intro i ih;rw [runStateSucc]
    by_cases z:F (runState i s)=Z
    · rw [moveEmptyModel _ z];exact ih
    · exact (rankMoveD k (runState i s) z ih).1

/-- Exact bounded first crossing in an arbitrary original terminal stack
run, not restricted to the diagonal initialization. -/
def stateBoundaryTest : PR 2:=
  let a:=one first (.proj 1)
  let s:=one second (.proj 1)
  eqIf (two rawLess a (one rankPR (two runStatePR (.proj 0) s))) (constant 1) .zero (constant 1)
def stateEntry (t a s:M):M:=at2 (selectWithin stateBoundaryTest) t (pairN a s)
theorem stateBoundaryExact (i a s:M):at2 stateBoundaryTest i (pairN a s)=O↔lessM a (rankM (runState i s))≠O:=by
  unfold stateBoundaryTest at2
  simp only [eqIfE',twoE,oneE,Equations.proj,fE,gE,constE,Equations.zero]
  change (if lessM (F (pairN a s)) (rankM (runState i (G (pairN a s))))=O then Z else (O:M))=O↔_
  rw [fstPair,sndPair]
  split <;> simp_all [show (Z:M)≠(O:M) from fun e=>Equations.nz _ e.symm]
theorem stateEntryBound (t a s:M)(h:lessM a (rankM (runState t s))≠O):stateEntry t a s≤ₚt∧lessM a (rankM (runState (stateEntry t a s) s))≠O∧∀ i:M,i<ₚstateEntry t a s→lessM a (rankM (runState i s))=O:=by
  have ok:at2 stateBoundaryTest t (pairN a s)=O:=(stateBoundaryExact _ _ _).mpr h
  have sel:=selectWithinModel stateBoundaryTest t (pairN a s) ok
  change at2 (leastAccept stateBoundaryTest) (stateEntry t a s) (pairN a s)=O at sel
  obtain ⟨good,early⟩:=(leastAcceptModelLocal _ _ _).mp sel
  refine ⟨?_,(stateBoundaryExact _ _ _).mp good,?_⟩
  · rcases leOrLt (stateEntry t a s) t with e|e
    · exact e
    · exact False.elim (earlierRejects _ _ _ _ ok e early)
  · intro i hi;by_contra ne
    exact earlierRejects _ _ _ _ ((stateBoundaryExact _ _ _).mpr ne) hi early

theorem stateInitialEntry (t a s k:M)(ha:validM a=O)(norm:normM a≤ₚG s)
    (dom:domainM (S k) (rankM s)=O)(initial:lessM a (rankM s)=O)(term:F (runState t s)=Z):
    stateEntry t a s≤ₚt∧rankM (runState (stateEntry t a s) s)=a∧G s≤ₚG (runState (stateEntry t a s) s):=by
  have stop:rankM (runState t s)=Z:=by rw [rankExact,term,reverseZero]
  have h:=stateEntryBound t a s (by rw [stop,lessZeroRight];exact fun e=>Equations.nz _ e.symm)
  let j:=stateEntry t a s
  change j≤ₚt∧lessM a (rankM (runState j s))≠O∧_ at h
  rcases casesZS j with z|⟨i,z⟩
  · rw [z,runStateZero] at h;exact False.elim (h.2.1 initial)
  · have prev:=h.2.2 i (show i<ₚj from by rw [z];exact leR _)
    have live:F (runState i s)≠Z:=by
      intro e;rw [rankExact,e,reverseZero,lessZeroRight] at prev;exact Equations.nz _ prev.symm
    have step:rankM (runState (S i) s)=fundM (rankM (runState i s)) (G (runState i s)):=by rw [runStateSucc,hardyRankStep _ live]
    have v:=((domainCheckIff _ _).mp (runStateDomain k s dom i)).1
    have f:=fundBound (rankM (runState i s)) a (G (runState i s)) v ha prev (leTrans norm (valueGe _ _))
    have eq:rankM (runState j s)=a:=by
      rw [z,step]
      rcases f with lt|e
      · have no:=h.2.1;rw [z,step] at no;exact False.elim (no lt)
      · exact e.2.symm
    exact ⟨h.1,eq,valueGe _ _⟩

abbrev omegaFourRank : M:=consN (finiteExp (lit 4)) Z
abbrev omegaOmegaRank : M:=consN (consN (unitExp:M) Z) Z

theorem finiteExpDomain :∀ p:M,domainM (S Z) (finiteExp p)=O:=by
  apply Model.induction (fun p:M=>domainM (S Z) (finiteExp p)=O) (by unfold domainM finiteExp;pra_matrix)
  · unfold finiteExp;rw [copiesZero];exact zeroDomain _
  · intro p ih;unfold finiteExp;rw [copiesSucc]
    apply (domainConsIff _ _ _).mpr
    refine ⟨zeroDomain _,ih,?_⟩
    rcases casesZS p with z|⟨j,z⟩
    · rw [z,copiesZero];exact .inl rfl
    · rw [z,copiesSucc,headCons,lessZeroRight];exact .inr rfl

theorem omegaFourValid :validM (omegaFourRank:M)=O:=by
  have h:domainM (S (S Z)) (omegaFourRank:M)=O:=(domainConsIff _ _ _).mpr ⟨finiteExpDomain _,zeroDomain _,.inl rfl⟩
  exact ((domainCheckIff _ _).mp h).1

theorem finiteExpNorm (p n:M)(h:p≤ₚn):normM (finiteExp p)≤ₚn:=by
  have both:∀ p:M,p≤ₚn→normM (finiteExp p)≤ₚn∧runCoeffM (finiteExp p)=p:=by
    apply Model.induction (fun p:M=>p≤ₚn→normM (finiteExp p)≤ₚn∧runCoeffM (finiteExp p)=p) (by unfold LEq finiteExp normM runCoeffM;pra_matrix)
    · intro _;rw [show finiteExp (Z:M)=Z from copiesZero _ _,normZero,coeffZero];exact ⟨leZ _,rfl⟩
    · intro p ih hs
      have prev:=ih (leTrans (leStep p) hs)
      change normM (copiesM (S p) Z Z)≤ₚn∧runCoeffM (copiesM (S p) Z Z)=S p
      rw [copiesSucc,runCoeffCons]
      have co:coeffCons Z (finiteExp p)=S p:=by
        unfold coeffCons
        rcases casesZS p with z|⟨j,z⟩
        · rw [z,show finiteExp (Z:M)=Z from copiesZero _ _,ite_eq_left rfl];rfl
        · have nz:finiteExp (S j)≠Z:=by unfold finiteExp;rw [copiesSucc];exact Equations.nz _
          rw [z,ite_eq_right nz,show head (finiteExp (S j))=Z from by unfold finiteExp;rw [copiesSucc,headCons],ite_eq_left rfl,←z,prev.2]
      change normM (consN Z (finiteExp p))≤ₚn∧coeffCons Z (finiteExp p)=S p
      rw [normConsLe,co,normZero]
      exact ⟨⟨hs,leZ _,prev.1⟩,rfl⟩
  exact (both p h).1

theorem omegaFourNorm (c:M)(hc:lit 4≤ₚc):normM (omegaFourRank:M)≤ₚc:=by
  change normM (consN (finiteExp (lit 4)) Z)≤ₚc
  rw [normConsLe,coeffCons,normZero,ite_eq_left rfl]
  have h4:S (S (S (S Z)))≤ₚc:=hc
  have h1:S Z≤ₚc:=leTrans (leStep (S Z)) (leTrans (leStep (S (S Z))) (leTrans (leStep (S (S (S Z)))) h4))
  exact ⟨h1,finiteExpNorm _ _ hc,leZ _⟩

theorem omegaFourLtOmegaOmega :lessM (omegaFourRank:M) omegaOmegaRank=O:=by
  change lessM (consN (finiteExp (lit 4:M)) Z) (consN (consN (unitExp:M) Z) Z)=O
  have q:=PALogic.Spec.PA.Signed.Induction.finiteOrdinalBelowOmega (lit 4:M)
  rw [PALogic.Spec.PA.Signed.Identity.finiteOrdinalExact] at q
  exact headLower _ _ _ _ q

#print axioms stateInitialEntry
#print axioms rankSingletonState
#print axioms omegaFourValid
#print axioms omegaFourNorm
#print axioms omegaFourLtOmegaOmega
end Aperture.PRA.LiteralDiagonal.StepDown.Dynamic
