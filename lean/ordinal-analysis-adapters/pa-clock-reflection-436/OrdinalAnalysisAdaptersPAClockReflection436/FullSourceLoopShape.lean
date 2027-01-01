import OrdinalAnalysisAdaptersPAClockReflection436.UnifiedSourceLeafRead
import OrdinalAnalysisAdaptersPAClockReflection436.ProperLocalLaws
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace PALogic.Spec.PA.Signed.Preproof.FullSource
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Preproof
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open Aperture.PRA.LiteralDiagonal.Model Aperture.PRA.LiteralDiagonal.StepDown
open BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M:Type}[Ops M][Model M]
private theorem nL (a b:Nat)(h:a≠b):(lit a:M)≠lit b:=fun e=>h (litInjective a b e)

open Induction in
theorem loopLeafFields (s d:M):
    let p:=UnifiedSource.leafM (lit 4) s d
    Preproof.endM p=Induction.endM s∧ordM p=ResourceRank.rankM s∧cutM p=syntaxBudget d∧accM p=Z:=by
  dsimp only
  obtain ⟨_,he,ho,hc,ha,_,_,_⟩:=UnifiedSource.fields (lit 4) s d
  unfold UnifiedSource.endOf at he
  simp only [show (lit 4:M)≠Z from Equations.nz _,show (lit 4:M)≠O from nL 4 1 (by decide),nL 4 2 (by decide),nL 4 3 (by decide),ite_true,ite_false] at he
  unfold UnifiedSource.ordOf at ho
  simp only [show (lit 4:M)≠Z from Equations.nz _,show (lit 4:M)≠O from nL 4 1 (by decide),nL 4 2 (by decide),nL 4 3 (by decide),ite_true,ite_false] at ho
  unfold UnifiedSource.cutOf at hc;rw [ite_eq_right (nL 4 2 (by decide))] at hc
  exact ⟨he,ho,hc,ha⟩

open Induction in
theorem loopCutBound (x a n d:M)(ha:at1 formHeightPR a≠Z)(hs:at1 logicalSizePR a≤ₚS d):
    cutRank (predLit x a n)≤ₚsyntaxBudget d:=by
  unfold predLit
  rw [cutRankNeg]
  unfold instRaw
  rw [logicalSizeSub _ _ _ ha]
  have b:P (at1 logicalSizePR a)≤ₚat1 logicalSizePR a:=by
    rcases casesZS (at1 logicalSizePR a) with z|⟨u,e⟩
    · rw [z,predZ];exact leR _
    · rw [e,predS];exact leStep _
  exact leTrans b (leTrans hs (by unfold syntaxBudget;exact leTrans (leParts _ _) (leTrans (leParts _ _) (leTrans (leStep _) (leStep _)))))

open Induction in
private theorem shapeLoop (x a n w i d:M)(ha:at1 formHeightPR a≠Z)(sz:at1 logicalSizePR a≤ₚS d):
    ruleShape (UnifiedSource.leafM (lit 4) (Induction.nodeM Z x a n w) d) i (ProperLoop.ruleM (Induction.nodeM Z x a n w) i):=by
  rcases casesZS n with z|⟨u,e⟩
  · rw [z,(ProperLoop.loopZeroRule x a w i).1]
    exact tagAccessShape _ _ _ (ruleViewFields (lit 7) _ _ _).1
  · rw [e,(ProperLoop.loopSuccRule x a u w i).1]
    apply (tagCutShape _ _ _ (ruleViewFields (lit 6) _ _ _).1).mpr
    rw [(ruleViewFields (lit 6) _ _ _).2.1,(ruleViewFields (lit 6) _ _ _).2.2.2,(loopLeafFields _ _).2.2.1]
    refine ⟨(validNeg _).mpr (principalAllBranchValid _ _ _ ha),loopCutBound x a u d ha sz,?_⟩
    by_cases z:i=Z
    · rw [z,condZ,ite_eq_left rfl]
    · rw [condNZ z,ite_eq_right z]
open Induction in
private theorem shapeWitness (x a n w i d:M)(ha:at1 formHeightPR a≠Z)(hs:member (stepLit x a) w):
    ruleShape (UnifiedSource.leafM (lit 4) (Induction.nodeM O x a n w) d) i (ProperLoop.ruleM (Induction.nodeM O x a n w) i):=by
  have loc:=ProperLoop.witnessRule x a n w i ha hs
  rw [loc.1]
  let A:=stepLit x a
  let B:=if i=Z then pairN (lit 2) n else conjLit x a n
  change ruleShape _ i (ruleViewM (lit 4) A n B)
  have f:=ruleViewFields (lit 4:M) A n B
  unfold ruleShape
  dsimp only
  rw [f.1,ite_eq_right (show (lit 4:M)≠Z from Equations.nz _),ite_eq_right (nL 4 7 (by decide)),ite_eq_right (nL 4 6 (by decide)),
    ite_eq_right (show (lit 4:M)≠O from nL 4 1 (by decide)),ite_eq_right (nL 4 2 (by decide)),ite_eq_right (nL 4 3 (by decide)),ite_eq_left rfl,f.2.1,f.2.2.1,f.2.2.2]
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · rw [f.2.1];apply (validNeg _).mpr
    rw [stepAllMExact,formAll,formImp]
    exact (uPos _).mpr ((bPos _ _).mpr ⟨ha,formSubHeight _ _ (succVarValid _) _ ha⟩)
  · rw [f.2.1,(loopLeafFields _ _).1];exact loc.2.1
  · rw [f.2.1,f.1]
    change viewTag (stepLit x a) Z=lit 4
    rw [viewTagInvariant (stepLit x a) Z n]
    unfold viewTag
    rw [loc.2.2.1,pv,fstPair]
  · unfold B viewLeft A
    rw [loc.2.2.1,pv,sndPair,fstPair]
    by_cases z:i=Z
    · rw [z,condZ,ite_eq_left rfl]
    · rw [condNZ z,ite_eq_right z]
private theorem properConjView (q i A B:M)(v:signedValid A)(h:member A (Preproof.endM q))
    (tag:viewTag A Z=O)(branch:B=branchOf A i):ruleShape q i (ruleViewM O A Z B):=by
  have f:=ruleViewFields (O:M) A Z B
  apply (tagLogicalShape _ _ _ (f.1.symm ▸ (show (O:M)≠Z from Equations.nz _))
    (f.1.symm ▸ (show (O:M)≠lit 6 from nL 1 6 (by decide)))
    (f.1.symm ▸ (show (O:M)≠lit 7 from nL 1 7 (by decide)))).mpr
  refine ⟨⟨f.2.1.symm ▸ v,?_,?_⟩,?_⟩
  · rw [f.2.1];exact h
  · rw [f.2.1,f.1];exact tag
  · rw [f.1,ite_eq_left rfl,f.2.2.2,f.2.1];exact branch

open Induction in
private theorem conjValid (x a n:M)(ha:at1 formHeightPR a≠Z):signedValid (conjLit x a n):=by
  apply (validNeg _).mpr
  rw [formImp]
  exact (bPos _ _).mpr ⟨principalAllBranchValid _ _ _ ha,principalAllBranchValid _ _ _ ha⟩

open Induction in
private theorem conjTag (x a n w i:M)(hc:member (conjLit x a n) w):viewTag (conjLit x a n) Z=O:=by
  rw [viewTagInvariant _ Z i]
  unfold viewTag
  rw [(ProperLoop.conjRule x a n w i hc).2.2.1,pv,fstPair];rfl

private theorem branchOfView (A i L R:M)(h:principalM A i=pv 1 L R):
    (if i=Z then L else R)=branchOf A i:=by
  rw [branchOfExact]
  unfold viewTag viewLeft viewRight
  rw [h]
  simp only [pv,fstPair,sndPair,show (lit 1:M)=O from rfl,ite_eq_left rfl];rfl

open Induction in
private theorem conjBranch (x a n w i:M)(hc:member (conjLit x a n) w):
    (if i=Z then rawPos (instRaw x a n) else rawNeg (instRaw x a (S n)))=branchOf (conjLit x a n) i:=
  branchOfView _ _ _ _ (ProperLoop.conjRule x a n w i hc).2.2.1

open Induction in
private theorem conjMember (x a n w i d:M)(hc:member (conjLit x a n) w):
    member (conjLit x a n) (Preproof.endM (UnifiedSource.leafM (lit 4) (Induction.nodeM (lit 2) x a n w) d)):=by
  rw [(loopLeafFields _ _).1]
  exact (ProperLoop.conjRule x a n w i hc).2.1

open Induction in
private theorem shapeConj (x a n w i d:M)(ha:at1 formHeightPR a≠Z)(hc:member (conjLit x a n) w):
    ruleShape (UnifiedSource.leafM (lit 4) (Induction.nodeM (lit 2) x a n w) d) i (ProperLoop.ruleM (Induction.nodeM (lit 2) x a n w) i):=by
  have e:ProperLoop.ruleM (Induction.nodeM (lit 2) x a n w) i=ruleViewM O (conjLit x a n) Z
      (if i=Z then rawPos (instRaw x a n) else rawNeg (instRaw x a (S n))):=(ProperLoop.conjRule x a n w i hc).1
  exact e.symm ▸ properConjView _ _ _ _ (conjValid x a n ha) (conjMember x a n w i d hc) (conjTag x a n w i hc) (conjBranch x a n w i hc)

open Induction in
theorem loopShape (p i d:M)(h:ProperLoop.SourceGuard p d):
    ruleShape (UnifiedSource.leafM (lit 4) p d) i (ProperLoop.ruleM p i):=by
  have live:=h.1.2.1
  have sz:=h.2.2
  cases h.1.1 with
  | loop x a n w ha hb hs=>
    rw [(Induction.nodeFields (Z:M) x a n w).2.2.1] at sz
    exact shapeLoop x a n w i d ha sz
  | witness x a n w ha hp hq hs=>exact shapeWitness x a n w i d ha hs
  | conj x a n w ha hp hq hc=>exact shapeConj x a n w i d ha hc
  | identity q hv=>
    rw [show modeM (pairN (lit 3) q)=lit 3 from fstPair _ _] at live
    exact False.elim (notLT _ live)

private theorem stableViews (t A n b c:M)(no2:t≠lit 2)(no5:t≠lit 5):
    stableRule (ruleViewM t A n b) (ruleViewM t A n c):=by
  unfold stableRule
  rw [(ruleViewFields t A n b).1,(ruleViewFields t A n c).1,(ruleViewFields t A n b).2.1,(ruleViewFields t A n c).2.1,
      (ruleViewFields t A n b).2.2.1,(ruleViewFields t A n c).2.2.1]
  exact ⟨rfl,fun _ _=>rfl,fun _=>rfl,fun h=>False.elim (h.elim no2 no5)⟩

open Induction in
theorem loopStable (p i j:M)(h:ProperLoop.LiveGuard p):
    stableRule (ProperLoop.ruleM p i) (ProperLoop.ruleM p j):=by
  have live:=h.2.1
  cases h.1 with
  | loop x a n w ha hb hs=>
    rcases casesZS n with z|⟨u,e⟩
    · rw [z,(ProperLoop.loopZeroRule x a w i).1,(ProperLoop.loopZeroRule x a w j).1]
      exact stableViews _ _ _ _ _ (nL 7 2 (by decide)) (nL 7 5 (by decide))
    · rw [e,(ProperLoop.loopSuccRule x a u w i).1,(ProperLoop.loopSuccRule x a u w j).1]
      exact stableViews _ _ _ _ _ (nL 6 2 (by decide)) (nL 6 5 (by decide))
  | witness x a n w ha hp hq hs=>
    rw [(ProperLoop.witnessRule x a n w i ha hs).1,(ProperLoop.witnessRule x a n w j ha hs).1]
    exact stableViews _ _ _ _ _ (nL 4 2 (by decide)) (nL 4 5 (by decide))
  | conj x a n w ha hp hq hc=>
    rw [(ProperLoop.conjRule x a n w i hc).1,(ProperLoop.conjRule x a n w j hc).1]
    exact stableViews _ _ _ _ _ (nL 1 2 (by decide)) (nL 1 5 (by decide))
  | identity q hv=>
    rw [show modeM (pairN (lit 3) q)=lit 3 from fstPair _ _] at live
    exact False.elim (notLT _ live)

#print axioms loopShape
#print axioms loopStable
end PALogic.Spec.PA.Signed.Preproof.FullSource
