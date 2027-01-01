import OrdinalAnalysisAdaptersPAClockReflection436.InductionResourceRank
import OrdinalAnalysisAdaptersPAClockReflection436.ProperResource
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace PALogic.Spec.PA.Signed.Induction.ProperLoop
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Induction
open PALogic.Spec.PA.NumericSyntax.Model PALogic.Spec.PA.NumericSyntax
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M:Type}[Ops M][Model M]
attribute [local irreducible] formHeightPR

/-- Proper induction templates retain the actual initial absence zero.
The extra guard is mathematical provenance, not invented membership
from the maximum of the resource roster. -/
def LiveGuard (p:M):Prop:=Valid p∧modeM p<ₚlit 3∧member (pairN (lit 3) Z) (wM p)
def predLitPR {k:Nat}(x a n:PR k):PR k:=negativePR (instPR x a n)
def succLitPR {k:Nat}(x a n:PR k):PR k:=positivePR (instPR x a (inc n))
def conjLitPR {k:Nat}(x a n:PR k):PR k:=negativePR (impRaw (instPR x a n) (instPR x a (inc n)))
def checkPR:PR 1:=
  let t:=modeP
  let x:=xP
  let a:=aP
  let n:=nP
  let w:=wP
  let b:=two memberPR' (predLitPR x a .zero) w
  let s:=two memberPR' (negativePR (stepAllPR x a)) w
  let p:=two memberPR' (predLitPR x a n) w
  let q:=two memberPR' (succLitPR x a n) w
  let c:=two memberPR' (conjLitPR x a n) w
  let r:=two memberPR' (absentPR .zero) w
  let andBit:=fun (u v:PR 1)=>eqIf u (constant 1) v .zero
  chooseZero (one formHeightPR a) .zero
    (andBit r (chooseZero t (andBit b s)
      (eqIf t (constant 1) (andBit p (andBit q s))
        (eqIf t (constant 2) (andBit p (andBit q c)) .zero))))

theorem readGuard (p:M):at1 checkPR p=O↔
    at1 formHeightPR (aM p)≠Z ∧ member (pairN (lit 3) Z) (wM p) ∧
      ((modeM p=Z∧member (baseLit (xM p) (aM p)) (wM p)∧member (stepLit (xM p) (aM p)) (wM p))∨
      (modeM p=O∧member (predLit (xM p) (aM p) (nM p)) (wM p)∧member (succLit (xM p) (aM p) (nM p)) (wM p)∧member (stepLit (xM p) (aM p)) (wM p))∨
      (modeM p=lit 2∧member (predLit (xM p) (aM p) (nM p)) (wM p)∧member (succLit (xM p) (aM p) (nM p)) (wM p)∧member (conjLit (xM p) (aM p) (nM p)) (wM p))) := by
  unfold checkPR at1
  simp only [chooseE,oneE,eqIfE',constE,twoE,Equations.zero,absentPR,pairE,predLitPR,succLitPR,conjLitPR,negativePR,positivePR,instExact,stepAllExact,incE,impRaw]
  simp only [←stepAllMExact]
  let hb:=member (baseLit (xM p) (aM p)) (wM p)
  let hs:=member (stepLit (xM p) (aM p)) (wM p)
  let hp:=member (predLit (xM p) (aM p) (nM p)) (wM p)
  let hq:=member (succLit (xM p) (aM p) (nM p)) (wM p)
  let hc:=member (conjLit (xM p) (aM p) (nM p)) (wM p)
  let hr:=member (pairN (lit 3) Z) (wM p)
  let bit (P:Prop):M:=if P then O else Z
  have bitMember (a w:M):at2 memberPR' a w=bit (member a w):=by
    unfold bit
    by_cases h:member a w
    · rw [ite_eq_left h];exact h
    · rw [ite_eq_right h]
      unfold memberPR' at2
      rw [eqIfE']
      simp only [twoE,Equations.proj]
      change (if deleteM a w=w then _ else _)=Z
      rw [ite_eq_left (by by_contra e;exact h ((memberExact _ _).mpr e)),Equations.zero]
  change cond (at1 formHeightPR (aM p)) Z
    (if hr then cond (modeM p) (if hb then at2 memberPR' (stepLit (xM p) (aM p)) (wM p) else Z)
      (if modeM p=O then if hp then if hq then at2 memberPR' (stepLit (xM p) (aM p)) (wM p) else Z else Z
       else if modeM p=lit 2 then if hp then if hq then at2 memberPR' (conjLit (xM p) (aM p) (nM p)) (wM p) else Z else Z else Z)
     else Z)=O↔at1 formHeightPR (aM p)≠Z∧hr∧
      ((modeM p=Z∧hb∧hs)∨(modeM p=O∧hp∧hq∧hs)∨(modeM p=lit 2∧hp∧hq∧hc))
  rw [show at2 memberPR' (stepLit (xM p) (aM p)) (wM p)=bit hs from bitMember _ _,show at2 memberPR' (conjLit (xM p) (aM p) (nM p)) (wM p)=bit hc from bitMember _ _]
  change cond (at1 formHeightPR (aM p)) Z
    (if hr then cond (modeM p) (if hb then bit hs else Z)
      (if modeM p=O then if hp then if hq then bit hs else Z else Z
       else if modeM p=lit 2 then if hp then if hq then bit hc else Z else Z else Z)
    else Z)=O↔_
  unfold bit
  have condIf (u v w:M):cond u v w=if u=Z then v else w:=by
    by_cases h:u=Z
    · rw [h,condZ,ite_eq_left rfl]
    · rw [condNZ h,ite_eq_right h]
  simp only [condIf]
  have nz:(O:M)≠Z:=Equations.nz _
  have zn:(Z:M)≠O:=fun e=>nz e.symm
  have z2:(Z:M)≠lit 2:=fun e=>Equations.nz _ e.symm
  have o2:(O:M)≠lit 2:=fun e=>by have z:=litInjective 1 2 e;contradiction
  by_cases ha:at1 formHeightPR (aM p)=Z
  · simp [ha,zn]
  · by_cases r:hr
    · by_cases t:modeM p=Z
      · by_cases b:hb <;> by_cases s:hs <;> simp [ha,r,t,b,s,zn,z2]
      · by_cases o:modeM p=O
        · by_cases b:hp <;> by_cases q:hq <;> by_cases s:hs <;> simp [ha,r,t,o,b,q,s,zn,nz,o2]
        · by_cases e:modeM p=lit 2
          · by_cases b:hp <;> by_cases q:hq <;> by_cases c:hc <;> simp [ha,r,t,o,e,b,q,c,zn,show (lit 2:M)≠Z from Equations.nz _,show (lit 2:M)≠O from fun e=>o2 e.symm]
          · simp [ha,r,t,o,e,zn]
    · simp [ha,r,zn]

#print axioms readGuard
end PALogic.Spec.PA.Signed.Induction.ProperLoop
