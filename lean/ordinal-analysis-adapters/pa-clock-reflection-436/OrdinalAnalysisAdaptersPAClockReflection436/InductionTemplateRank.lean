import OrdinalAnalysisAdaptersPAClockReflection436.InductionTemplateValidity
import OrdinalAnalysisAdaptersPAClockReflection436.IdentityFiniteRank
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.Induction
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open Aperture.PRA.LiteralDiagonal.Model
open BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Aperture.PRA.Model M]
attribute [local instance] Classical.propDecidable
attribute [local irreducible] logicalSizePR

def twiceSizePR :PR 1:=add (one logicalSizePR aP) (one logicalSizePR aP)
def countPR :PR 1:=
  chooseZero modeP (add (inc (inc (inc (inc twiceSizePR)))) nP)
    (eqIf modeP (constant 1) (inc (inc (inc twiceSizePR)))
      (eqIf modeP (constant 2) (inc (inc twiceSizePR)) (one Identity.countPR payloadP)))
def countM (p:M):M:=at1 countPR p
def doubleSize (a:M):M:=at1 logicalSizePR a⊕ₚat1 logicalSizePR a
theorem countExact (p:M):countM p=
    if modeM p=Z then S (S (S (S (doubleSize (aM p)))))⊕ₚnM p
    else if modeM p=O then S (S (S (doubleSize (aM p))))
    else if modeM p=lit 2 then S (S (doubleSize (aM p))) else Identity.countM (innerM p) := by
  unfold countM countPR at1 twiceSizePR
  simp only [chooseE,eqIfE',incE,addE,oneE,constE]
  change cond (modeM p) _ _=_
  by_cases h:modeM p=Z
  · rw [h,condZ,ite_eq_left (show (Z:M)=Z from rfl)];rfl
  · rw [condNZ h,ite_eq_right h]
    rfl
private theorem loopCount (x a n w:M):countM (nodeM Z x a n w)=S (S (S (S (doubleSize a))))⊕ₚn := by
  obtain ⟨t,u,v,r,s⟩:=nodeFields (Z:M) x a n w
  rw [countExact,t,v,r,ite_eq_left (show (Z:M)=Z from rfl)]
private theorem witnessCount (x a n w:M):countM (nodeM O x a n w)=S (S (S (doubleSize a))) := by
  obtain ⟨t,u,v,r,s⟩:=nodeFields (O:M) x a n w
  rw [countExact,t,v,ite_eq_right (show (O:M)≠Z from Equations.nz _),ite_eq_left (show (O:M)=O from rfl)]
private theorem conjCount (x a n w:M):countM (nodeM (lit 2) x a n w)=S (S (doubleSize a)) := by
  obtain ⟨t,u,v,r,s⟩:=nodeFields (lit 2:M) x a n w
  rw [countExact,t,v,ite_eq_right (show (lit 2:M)≠Z from Equations.nz _),
    ite_eq_right (show (lit 2:M)≠O from fun e=>by have h:=litInjective 2 1 e;contradiction),ite_eq_left rfl]
theorem identityCount (p:M):countM (pairN (lit 3) p)=Identity.countM p := by
  have t:modeM (pairN (lit 3) p)=lit 3:=fstPair _ _
  have w:innerM (pairN (lit 3) p)=p:=sndPair _ _
  rw [countExact,t,ite_eq_right (show (lit 3:M)≠Z from Equations.nz _),ite_eq_right (show (lit 3:M)≠O from fun e=>by have h:=litInjective 3 1 e;contradiction),
    ite_eq_right (show (lit 3:M)≠lit 2 from fun e=>by have h:=litInjective 3 2 e;contradiction),w]
private theorem identityAtSize (x a n w:M)(ha:at1 formHeightPR a≠Z):
    Identity.countM (Identity.nodeM Z (instRaw x a n) w Z)=S (doubleSize a) := by
  obtain ⟨t,f,s,r⟩:=Identity.nodeFields (Z:M) (instRaw x a n) w Z
  rw [Identity.countExact,t,f,ite_eq_left (show (Z:M)=Z from rfl)]
  unfold doubleSize instRaw
  rw [logicalSizeSub _ _ _ ha]

/-- A valid nonterminal induction-template state strictly decreases the
actual finite rank on every branch; the identity wrapper simply
delegates the literal identity-state rank. -/
theorem nextCountStrict (p i:M)(h:Valid p)
    (live:modeM p≠lit 3∨F (Identity.ruleM (innerM p) i)≠Z):
    countM (nextM p i)<ₚcountM p := by
  cases h with
  | loop x a n w ha hb hs=>
    rcases casesZS n with z|⟨k,e⟩
    · rw [z,loopZeroNext,identityCount,identityAtSize _ _ _ _ ha,loopCount,addZ]
      exact leTrans (leStep _) (leStep _)
    · rw [e,loopSuccNext,loopCount,addS]
      by_cases z:i=Z
      · rw [ite_eq_left z,loopCount];exact leR _
      · rw [ite_eq_right z,witnessCount]
        exact leTrans (leParts (S (S (S (S (doubleSize a))))) k) (leStep _)
  | witness x a n w ha hp hq hs=>
    rw [witnessNext,conjCount,witnessCount];exact leR _
  | conj x a n w ha hp hq hc=>
    rw [conjNext,conjCount]
    by_cases z:i=Z
    · rw [ite_eq_left z,identityCount,identityAtSize _ _ _ _ ha];exact leR _
    · rw [ite_eq_right z,identityCount,identityAtSize _ _ _ _ ha];exact leR _
  | identity p h=>
    rw [identityNext,identityCount,identityCount]
    have t:modeM (pairN (lit 3) p)=lit 3:=fstPair _ _
    have en:innerM (pairN (lit 3) p)=p:=sndPair _ _
    rw [t,en] at live
    exact (Identity.identityStepAdmitted p i h (live.resolve_left (fun e=>e rfl))).2

def ordinalPR :PR 1:=one Identity.finiteOrdinalPR countPR
def ordinalM (p:M):M:=at1 ordinalPR p
theorem ordinalExact (p:M):ordinalM p=Identity.finiteOrdinal (countM p):=by unfold ordinalM ordinalPR at1;rw [oneE];rfl
theorem nextOrdinalStrict (p i:M)(h:Valid p)(live:modeM p≠lit 3∨F (Identity.ruleM (innerM p) i)≠Z):
    Valid (nextM p i)∧validM (ordinalM (nextM p i))=O∧lessM (ordinalM (nextM p i)) (ordinalM p)=O := by
  refine ⟨nextValid p i h,?_,?_⟩
  · rw [ordinalExact];exact Identity.finiteOrdinalValid _
  · rw [ordinalExact,ordinalExact];exact Identity.finiteOrdinalStrict _ _ (nextCountStrict p i h live)
#print axioms nextCountStrict
#print axioms nextOrdinalStrict
end PALogic.Spec.PA.Signed.Induction
