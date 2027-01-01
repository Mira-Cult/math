import OrdinalAnalysisAdaptersPAClockReflection436.FullSourceLoopShape
import OrdinalAnalysisAdaptersPAClockReflection436.UnifiedSourceLoopResource
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace PALogic.Spec.PA.Signed.Preproof.FullSource
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Preproof
open Aperture.PRA.LiteralDiagonal.Model Aperture.PRA.LiteralDiagonal.StepDown
open Aperture.PRA.LiteralDiagonal.StepDown.SmallRank
open BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M:Type}[Ops M][Model M]
private theorem nL (a b:Nat)(h:a≠b):(lit a:M)≠lit b:=fun e=>h (litInjective a b e)

open Induction in
theorem loopRuleData (p i:M)(h:ProperLoop.LiveGuard p):
    let r:=ProperLoop.ruleM p i
    rtag r≠Z∧rtag r≠lit 3∧
    (rtag r=lit 4↔modeM p=O)∧
    (rtag r=lit 4→ rwitness r=nM p)∧
    (rtag r=lit 6→cutResourceIndex (rprincipal r)=Z):=by
  dsimp only
  have live:=h.2.1
  cases h.1 with
  | loop x a n w ha hb hs=>
    rcases casesZS n with z|⟨u,e⟩
    · rw [z,(ProperLoop.loopZeroRule x a w i).1,(Induction.nodeFields (Z:M) x a Z w).1]
      unfold NormalizedIdentity.viewM rtag rprincipal rwitness
      simp [fstPair,sndPair,show (lit 7:M)≠Z from Equations.nz _,nL 7 3 (by decide),nL 7 4 (by decide),nL 7 6 (by decide),show (Z:M)≠O from fun e=>Equations.nz _ e.symm]
    · rw [e,(ProperLoop.loopSuccRule x a u w i).1,(Induction.nodeFields (Z:M) x a (S u) w).1]
      unfold NormalizedIdentity.viewM rtag rprincipal rwitness cutResourceIndex predLit
      simp [fstPair,sndPair,rawNeg,show (lit 6:M)≠Z from Equations.nz _,nL 6 3 (by decide),nL 6 4 (by decide),
        show (O:M)≠lit 2 from nL 1 2 (by decide),show (O:M)≠lit 3 from nL 1 3 (by decide),show (Z:M)≠O from fun e=>Equations.nz _ e.symm]
  | witness x a n w ha hp hq hs=>
    rw [(ProperLoop.witnessRule x a n w i ha hs).1,(Induction.nodeFields (O:M) x a n w).1,(Induction.nodeFields (O:M) x a n w).2.2.2.1]
    unfold NormalizedIdentity.viewM rtag rprincipal rwitness
    simp [fstPair,sndPair,show (lit 4:M)≠Z from Equations.nz _,nL 4 3 (by decide),nL 4 6 (by decide)]
  | conj x a n w ha hp hq hc=>
    rw [(ProperLoop.conjRule x a n w i hc).1,(Induction.nodeFields (lit 2:M) x a n w).1]
    unfold NormalizedIdentity.viewM rtag rprincipal rwitness
    simp [fstPair,sndPair,show (O:M)≠Z from Equations.nz _,show (O:M)≠lit 3 from nL 1 3 (by decide),show (O:M)≠lit 4 from nL 1 4 (by decide),show (O:M)≠lit 6 from nL 1 6 (by decide),show (lit 2:M)≠O from nL 2 1 (by decide)]
  | identity q hv=>
    rw [show modeM (pairN (lit 3) q)=lit 3 from fstPair _ _] at live
    exact False.elim (notLT _ live)

open Induction in
theorem loopOrdinaryEnd (p i:M)(h:ProperLoop.LiveGuard p)(nonres:¬(modeM p=O∧i=Z)):
    withExtras (ruleExtras (ProperLoop.ruleM p i)) (Induction.endM p) (Induction.endM (nextM p i)):=by
  have live:=h.2.1
  cases h.1 with
  | loop x a n w ha hb hs=>
    rcases casesZS n with z|⟨u,e⟩
    · rw [z,(ProperLoop.loopZeroRule x a w i).1,(ProperLoop.loopZeroRule x a w i).2]
      unfold withExtras ruleExtras NormalizedIdentity.viewM rtag
      rw [fstPair,ite_eq_left rfl,appendZero]
      exact fun _ e=>e
    · rw [e,(ProperLoop.loopSuccRule x a u w i).1,(ProperLoop.loopSuccRule x a u w i).2]
      unfold withExtras ruleExtras NormalizedIdentity.viewM rtag rbranch
      simp only [fstPair,sndPair,nL 6 7 (by decide),nL 6 3 (by decide),ite_false]
      rw [appendCons,appendZero]
      exact fun _ e=>e
  | witness x a n w ha hp hq hs=>
    have t:modeM (Induction.nodeM O x a n w)=O:=(Induction.nodeFields _ _ _ _ _).1
    have nz:i≠Z:=fun e=>nonres ⟨t,e⟩
    rw [(ProperLoop.witnessRule x a n w i ha hs).1,(ProperLoop.witnessRule x a n w i ha hs).2.2.2]
    unfold withExtras ruleExtras NormalizedIdentity.viewM rtag rbranch
    simp only [fstPair,sndPair,nL 4 7 (by decide),nL 4 3 (by decide),ite_false,ite_eq_right nz]
    rw [appendCons,appendZero]
    exact fun _ e=>e
  | conj x a n w ha hp hq hc=>
    rw [(ProperLoop.conjRule x a n w i hc).1,(ProperLoop.conjRule x a n w i hc).2.2.2]
    unfold withExtras ruleExtras NormalizedIdentity.viewM rtag rbranch
    simp only [fstPair,sndPair,show (O:M)≠lit 7 from nL 1 7 (by decide),show (O:M)≠lit 3 from nL 1 3 (by decide),ite_false]
    rw [appendCons,appendZero]
    exact fun _ e=>e
  | identity q hv=>
    rw [show modeM (pairN (lit 3) q)=lit 3 from fstPair _ _] at live
    exact False.elim (notLT _ live)

open Induction in
theorem loopResourceEnd (p d:M)(h:ProperLoop.SourceGuard p d)(t:modeM p=O):
    withExtras (ruleExtras (ProperLoop.ruleM p Z)) (Induction.endM p)
      (Preproof.endM (SmallPadding.padM (ProperLoop.resourcePred p Z) Z (ProperLoop.commonTail p) Z (S (S (nM p))))) :=by
  have child:=(UnifiedSource.loopResourcePadded p d h t).2.2.2
  have v:=h.1.1
  cases v with
  | loop x a n w ha hb hs=>rw [(Induction.nodeFields (Z:M) x a n w).1] at t;exact False.elim (Equations.nz _ t.symm)
  | witness x a n w ha hp hq hs=>
    rw [(ProperLoop.witnessRule x a n w Z ha hs).1,Induction.endExact,t,
      ite_eq_right (show (O:M)≠Z from Equations.nz _),ite_eq_right (show (O:M)≠lit 3 from nL 1 3 (by decide))]
    unfold withExtras ruleExtras NormalizedIdentity.viewM rtag rbranch
    simp only [fstPair,sndPair,nL 4 7 (by decide),nL 4 3 (by decide),ite_false,ite_eq_left rfl]
    rw [appendCons,appendZero,(Induction.nodeFields (O:M) x a n w).2.2.2.2]
    rw [(Induction.nodeFields (O:M) x a n w).2.2.2.1,(Induction.nodeFields (O:M) x a n w).2.2.2.2] at child
    rw [(Induction.nodeFields (O:M) x a n w).2.2.2.1,ite_true]
    exact child
  | conj x a n w ha hp hq hc=>rw [(Induction.nodeFields (lit 2:M) x a n w).1] at t;exact False.elim (nL 2 1 (by decide) t)
  | identity q hv=>rw [show modeM (pairN (lit 3) q)=lit 3 from fstPair _ _] at t;exact False.elim (nL 3 1 (by decide) t)

#print axioms loopRuleData
#print axioms loopOrdinaryEnd
#print axioms loopResourceEnd
end PALogic.Spec.PA.Signed.Preproof.FullSource
