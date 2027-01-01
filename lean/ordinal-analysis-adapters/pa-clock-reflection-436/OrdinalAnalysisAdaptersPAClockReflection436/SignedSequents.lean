import OrdinalAnalysisAdaptersPAClockReflection436.StackControlledSelection
import OrdinalAnalysisAdaptersPAModel436.PASyntaxConstructorModel
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
namespace PALogic.Spec.PA.Signed
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.Packed.Course Aperture.PRA.Packed.Rows
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open OrdinalProperties.Goodstein.Model BeeperPA.Ordinal.Coding.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable
/-- Tags 0 and 1 retain the actual original PA raw formula with polarity.
Tags 2 and 3 are the separate positive/negative parameter-membership
literals used by the infinitary accumulation calculus. -/
def positivePR {k:Nat}(p:PR k):PR k:=pair .zero p
def negativePR {k:Nat}(p:PR k):PR k:=pair (constant 1) p
def memberPR {k:Nat}(n:PR k):PR k:=pair (constant 2) n
def absentPR {k:Nat}(n:PR k):PR k:=pair (constant 3) n
def flipPR : PR 1:=
  let t:=first
  let p:=second
  chooseZero t (negativePR p)
    (eqIf t (constant 1) (positivePR p)
      (eqIf t (constant 2) (absentPR p)
        (eqIf t (constant 3) (memberPR p) .zero)))
def flipM (p:M):M:=at1 flipPR p
def signedValidPR : PR 1 :=
  chooseZero first (chooseZero (one formHeightPR second) .zero (constant 1))
    (eqIf first (constant 1) (chooseZero (one formHeightPR second) .zero (constant 1))
      (eqIf first (constant 2) (constant 1) (eqIf first (constant 3) (constant 1) .zero)))
def signedValid (p:M):Prop:=at1 signedValidPR p=O
private theorem firstPush (x:M):eval first (push x Fin.elim0)=F x:=rfl
private theorem secondPush (x:M):eval second (push x Fin.elim0)=G x:=rfl
theorem flipZero (a:M):flipM (pairN Z a)=pairN O a := by
  unfold flipM flipPR at1
  simp only [chooseE,fE,gE,firstPush,secondPush,positivePR,negativePR,pairE,constE,fstPair,sndPair,Equations.zero]
  rw [condZ];rfl
theorem flipOne (a:M):flipM (pairN O a)=pairN Z a := by
  unfold flipM flipPR at1
  simp only [chooseE,eqIfE',fE,gE,firstPush,secondPush,positivePR,negativePR,absentPR,memberPR,pairE,constE,fstPair,sndPair,Equations.zero]
  rw [condNZ (show (O:M)≠Z from Equations.nz _),show (O:M)=lit 1 from rfl]
  simp
theorem flipTwo (a:M):flipM (pairN (lit 2) a)=pairN (lit 3) a := by
  unfold flipM flipPR at1
  simp only [chooseE,eqIfE',fE,gE,firstPush,secondPush,positivePR,negativePR,absentPR,memberPR,pairE,constE,fstPair,sndPair,Equations.zero]
  rw [condNZ (show (lit 2:M)≠Z from Equations.nz _),ite_eq_right (fun e=>by have h:=litInjective _ 1 e;contradiction)]
  simp
theorem flipThree (a:M):flipM (pairN (lit 3) a)=pairN (lit 2) a := by
  unfold flipM flipPR at1
  simp only [chooseE,eqIfE',fE,gE,firstPush,secondPush,positivePR,negativePR,absentPR,memberPR,pairE,constE,fstPair,sndPair,Equations.zero]
  rw [condNZ (show (lit 3:M)≠Z from Equations.nz _),ite_eq_right (fun e=>by have h:=litInjective _ 1 e;contradiction),
    ite_eq_right (fun e=>by have h:=litInjective _ 2 e;contradiction)]
  simp
theorem signedValidExact (p:M):signedValid p↔
    ((F p=Z∨F p=O)∧at1 formHeightPR (G p)≠Z)∨F p=lit 2∨F p=lit 3 := by
  unfold signedValid signedValidPR at1
  simp only [chooseE,eqIfE',oneE,Equations.zero,constE,fE,gE,firstPush,secondPush,show (lit 1:M)=O from rfl]
  change cond (F p) (cond (at1 formHeightPR (G p)) Z O)
    (if F p=O then cond (at1 formHeightPR (G p)) Z O else if F p=lit 2 then O else if F p=lit 3 then O else Z)=O↔_
  have cc (x:M):cond x Z O=O↔x≠Z:=by
    by_cases z:x=Z
    · rw [z,condZ];simp [show (Z:M)≠O from fun e=>Equations.nz _ e.symm]
    · rw [condNZ z];simp [z]
  by_cases h:F p=Z
  · rw [h,condZ,cc]
    simp [show (Z:M)≠lit 2 from fun e=>Equations.nz _ e.symm,show (Z:M)≠lit 3 from fun e=>Equations.nz _ e.symm]
    rfl
  · rw [condNZ h]
    by_cases o:F p=O
    · rw [ite_eq_left o,cc]
      simp [h,o,show (O:M)≠lit 2 from fun e=>by have z:=litInjective 1 2 e;contradiction,show (O:M)≠lit 3 from fun e=>by have z:=litInjective 1 3 e;contradiction]
      rfl
    · rw [ite_eq_right o]
      by_cases a:F p=lit 2 <;> by_cases b:F p=lit 3 <;> simp [h,o,a,b,show (Z:M)≠O from fun e=>Equations.nz _ e.symm]
theorem flipInvolution (p:M)(h:signedValid p):flipM (flipM p)=p := by
  rcases (signedValidExact p).mp h with ⟨z|o,_⟩|z|z
  · nth_rewrite 1 [←decodePair p];rw [z,flipZero,flipOne,←z,decodePair]
  · nth_rewrite 1 [←decodePair p];rw [o,flipOne,flipZero,←o,decodePair]
  · nth_rewrite 1 [←decodePair p];rw [z,flipTwo,flipThree,←z,decodePair]
  · nth_rewrite 1 [←decodePair p];rw [z,flipThree,flipTwo,←z,decodePair]
#print axioms flipInvolution
end PALogic.Spec.PA.Signed
