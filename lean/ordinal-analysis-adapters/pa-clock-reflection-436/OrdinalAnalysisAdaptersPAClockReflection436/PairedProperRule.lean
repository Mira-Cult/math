import OrdinalAnalysisAdaptersPAClockReflection436.PairedProperCode
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
namespace PALogic.Spec.PA.Signed.PairedProper
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.PairedIdentity
open PALogic.Spec.PA.Signed.NormalizedIdentity (normalM pendingM originalP replyP modeP original reply mode normalFields pendingFields view viewM)
open Aperture.PRA.LiteralDiagonal.Model
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable
attribute [local irreducible] principalPR

def rawBranchPR : PR 2:=
  let r:=two pairRulePR (.proj 0) (.proj 1)
  eqIf (one first r) (constant 1)
    (chooseZero (.proj 1) (Identity.lhsView r) (Identity.rhsView r))
    (Identity.lhsView r)
noncomputable def rawBranch (p i:M):M:=if F (pairRule p i)=O then
    if i=Z then F (G (pairRule p i)) else G (G (pairRule p i)) else F (G (pairRule p i))
theorem rawBranchExact (p i:M):at2 rawBranchPR p i=rawBranch p i:=by
  unfold rawBranchPR rawBranch at2
  simp only [eqIfE',constE,oneE,twoE,Equations.proj,fE,gE,chooseE,Identity.lhsView,Identity.rhsView]
  change (if F (pairRule p i)=O then cond i (F (G (pairRule p i))) (G (G (pairRule p i))) else F (G (pairRule p i)))=_
  by_cases t:F (pairRule p i)=O
  · rw [ite_eq_left t,ite_eq_left t]
    by_cases z:i=Z
    · rw [z,condZ,ite_eq_left rfl]
    · rw [condNZ z,ite_eq_right z]
  · rw [ite_eq_right t,ite_eq_right t]

def rulePR : PR 2:=
  let s:PR 2:=.proj 0
  let i:PR 2:=.proj 1
  let p:=one actualP (one originalP s)
  let j:=one replyP s
  let r:=two pairRulePR p i
  let d:=two pairRulePR p j
  let wit:=two pairWitnessPR p i
  chooseZero (one modeP s)
    (chooseZero (one first r)
      (view .zero (two pairTrueLiteralPR p .zero) .zero .zero)
      (view (one first r) (one pairPrincipalPR p) wit
        (eqIf nextKindPR (constant 1) (memberPR wit) (two rawBranchPR p i))))
    (view (constant 2) (one pairPrincipalPR p) (two pairWitnessPR p j) (Identity.rhsView d))
def ruleM (s i:M):M:=at2 rulePR s i

theorem ruleNormal (q i:M):ruleM (normalM q) i=
    if F (pairRule (G q) i)=Z then viewM Z (pairTrueLiteral (G q) Z) Z Z else
    viewM (F (pairRule (G q) i)) (pairPrincipal (G q)) (pairWitness (G q) i)
      (if nextKind (normalM q) i=O then pairN (lit 2) (pairWitness (G q) i) else rawBranch (G q) i):=by
  unfold ruleM rulePR at2
  rw [chooseE,oneE,Equations.proj]
  change cond (mode (normalM q)) _ _=_
  rw [(normalFields q).1,condZ,chooseE]
  simp only [view,pairE,oneE,twoE,Equations.proj,Equations.zero,fE,eqIfE',constE,memberPR]
  change cond (F (pairRule (G (original (normalM q))) i))
    (viewM Z (pairTrueLiteral (G (original (normalM q))) Z) Z Z)
    (viewM (F (pairRule (G (original (normalM q))) i)) (pairPrincipal (G (original (normalM q))))
      (pairWitness (G (original (normalM q))) i)
      (if nextKind (normalM q) i=O then pairN (lit 2) (pairWitness (G (original (normalM q))) i)
        else at2 rawBranchPR (G (original (normalM q))) i))=_
  rw [(normalFields q).2.1,rawBranchExact]
  by_cases h:F (pairRule (G q) i)=Z
  · rw [h,condZ,ite_eq_left rfl]
  · rw [condNZ h,ite_eq_right h]

theorem rulePending (q i j:M):ruleM (pendingM q i) j=viewM (lit 2) (pairPrincipal (G q))
    (pairWitness (G q) i) (G (G (pairRule (G q) i))):=by
  unfold ruleM rulePR at2
  rw [chooseE,oneE,Equations.proj]
  change cond (mode (pendingM q i)) _ _=_
  rw [(pendingFields q i).1,condNZ (show (O:M)≠Z from Equations.nz _)]
  simp only [view,pairE,oneE,twoE,Equations.proj,constE,Identity.rhsView,gE]
  change viewM (lit 2) (pairPrincipal (G (original (pendingM q i))))
    (pairWitness (G (original (pendingM q i))) (reply (pendingM q i)))
    (G (G (pairRule (G (original (pendingM q i))) (reply (pendingM q i)))))=_
  rw [(pendingFields q i).2.1,(pendingFields q i).2.2]

/-- Terminal rule really chooses a true signed arithmetic atom in the
actual end roster under the same zero environment as the goal marker. -/
theorem terminalRule (s i:M)(h:Valid s)(stop:F (ruleM s i)=Z):
    let a:=F (G (ruleM s i))
    member a (endM s) ∧ (F (G a)=Z∨F (G a)=O) ∧
      ((F a=Z∧Identity.atomTruth (G a) Z)∨(F a=O∧¬Identity.atomTruth (G a) Z)):=by
  rcases casesValid s h with ⟨q,hq,rfl⟩|⟨q,j,hq,t,rfl⟩
  · rw [ruleNormal] at stop ⊢
    by_cases z:F (pairRule (G q) i)=Z
    · rw [ite_eq_left z,endNormal,viewM,sndPair,fstPair]
      have hv: (mateDecode (F q)).Realizes (G q):=(mateRealizesExact _ _).mp hq.1
      obtain ⟨_,shape,mem,sign⟩:=mateTerminal _ _ i Z hv z
      have same:F (PairedIdentity.plusM (G q))=F (minusM (G q)):=by rw [hv.2.1,hv.2.2.1];exact mateTags _ hv.1
      refine ⟨mem,?_⟩
      rcases sign with ⟨e,a⟩|⟨e,a⟩
      · rw [e,rawPos,fstPair,sndPair];exact ⟨shape,.inl ⟨rfl,a⟩⟩
      · rw [e,rawNeg,fstPair,sndPair];exact ⟨same ▸ shape,.inr ⟨rfl,a⟩⟩
    · rw [ite_eq_right z,viewM,fstPair] at stop
      exact False.elim (z stop)
  · rw [rulePending,viewM,fstPair] at stop
    exact False.elim (Equations.nz _ stop)

#print axioms ruleNormal
#print axioms terminalRule
end PALogic.Spec.PA.Signed.PairedProper
