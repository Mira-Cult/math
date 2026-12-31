import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativeAlphabetClassModel
import PRAL2Bridge.PRPredicateRoster
import L2Logic.PRProjectionRelations

set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.Goodstein.Model
open Aperture Bridge Code
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
open BeeperPA.Ordinal.Coding BeeperPA.Ordinal.Coding.Model
open OrdinalProperties.Goodstein.Coded
variable {M:Type}[Ops M][Aperture.PRA.Model M]
attribute [local instance] Classical.propDecidable

/-- Input order [word, prefix representative, prefix length, bound, grade]. -/
def classProgram : PR 5 :=
  let d:=two domainCode (inc (.proj 4)) (.proj 0)
  let pp:=two prefixCheck (.proj 2) (pair (.proj 0) (.proj 1))
  let w:=two (iterate tails) (.proj 2) (.proj 0)
  let t:PR 5:=constant 1
  eqIf d t (eqIf pp t
    (chooseZero w t (chooseZero (two rawLess (.proj 3) (hd w)) t .zero)) .zero) .zero

def classFlag (a p k e j:M):=eval classProgram (push a (push p (push k (push e (push j Fin.elim0)))))

theorem classProgramIff (a p k e j:M):
    classFlag a p k e j=O↔ClassCore j k p e a:=by
  unfold classFlag classProgram
  simp only [eqIfE',twoE,incE,Equations.proj,constE,chooseE,pairE,iterE,headE,Equations.zero]
  change (if domainM (S j) a=O then if prefixMTest k a p=O then
      cond (drop k a) O (cond (lessM e (head (drop k a))) O Z) else Z else Z)=O ↔ _
  unfold ClassCore
  by_cases d:domainM (S j) a=O
  · rw [ite_eq_left d]
    by_cases pr:prefixMTest k a p=O
    · rw [ite_eq_left pr]
      by_cases z:drop k a=Z
      · rw [z,condZ];simp [d,pr]
      · rw [condNZ z]
        by_cases lt:lessM e (head (drop k a))=Z
        · rw [lt,condZ];simp [d,pr,z]
        · rw [condNZ lt];simp [d,pr,z,lt,show (Z:M)≠O from fun e=>Equations.nz _ e.symm]
    · rw [ite_eq_right pr];simp [d,pr,show (Z:M)≠O from fun e=>Equations.nz _ e.symm]
  · rw [ite_eq_right d];simp [d,show (Z:M)≠O from fun e=>Equations.nz _ e.symm]

def dropProgram : PR 2 :=iterate tails
def slotProgram : PR 2 :=hd (two dropProgram (.proj 0) (.proj 1))
def liveProgram : PR 2 :=chooseZero (two dropProgram (.proj 0) (.proj 1)) .zero (constant 1)
def eqProgram : PR 2 :=eqIf (.proj 0) (.proj 1) (constant 1) .zero
def leProgram : PR 2 :=ltIf (.proj 1) (.proj 0) .zero (constant 1)
def ltProgram : PR 2 :=ltIf (.proj 0) (.proj 1) (constant 1) .zero
def countProgram : PR 3 :=
  two leadCountProgram (two dropProgram (.proj 0) (.proj 1)) (.proj 2)

theorem liveProgramIff (k a:M):at2 liveProgram k a=O↔drop k a≠Z:=by
  unfold liveProgram at2
  rw [chooseE,twoE,Equations.proj,Equations.proj,Equations.zero,constE]
  change cond (drop k a) Z O=O↔_
  by_cases z:drop k a=Z
  · rw [z,condZ];simp [show (Z:M)≠O from fun e=>Equations.nz _ e.symm]
  · rw [condNZ z];simp [z]

theorem eqProgramIff (a b:M):at2 eqProgram a b=O↔a=b:=by
  unfold at2 eqProgram
  rw [eqIfE',Equations.proj,Equations.proj,constE,Equations.zero]
  change (if a=b then O else Z)=O ↔ _
  by_cases h:a=b <;> simp [h,show (Z:M)≠O from fun e=>Equations.nz _ e.symm]

theorem leProgramIff (a b:M):at2 leProgram a b=O↔a≤ₚb:=by
  unfold at2 leProgram
  by_cases h:a≤ₚb
  · rw [ltIfNo _ _ _ _ _ (by rw [Equations.proj,Equations.proj];exact h),constE]
    exact iff_of_true rfl h
  · have lt:b<ₚa:=(leOrLt _ _).resolve_left h
    rw [ltIfYes _ _ _ _ _ (by rw [Equations.proj,Equations.proj];exact lt),Equations.zero]
    exact iff_of_false (fun e=>Equations.nz _ e.symm) h

theorem ltProgramIff (a b:M):at2 ltProgram a b=O↔a<ₚb:=by
  unfold at2 ltProgram
  by_cases h:a<ₚb
  · rw [ltIfYes _ _ _ _ _ (by rw [Equations.proj,Equations.proj];exact h),constE]
    exact iff_of_true rfl h
  · have le:b≤ₚa:=(leOrLt _ _).resolve_right h
    rw [ltIfNo _ _ _ _ _ (by rw [Equations.proj,Equations.proj];exact le),Equations.zero]
    exact iff_of_false (fun e=>Equations.nz _ e.symm) h

theorem slotProgramEq (k a:M):at2 slotProgram k a=slot k a:=by
  unfold at2 slotProgram
  rw [headE,twoE,Equations.proj,Equations.proj];rfl
theorem countProgramEq (k a e:M):at3 countProgram k a e=leadCount (drop k a) e:=by
  unfold at3 countProgram
  rw [twoE,twoE,Equations.proj,Equations.proj,Equations.proj];rfl

#print axioms classProgramIff
#print axioms countProgramEq
end OrdinalProperties.Goodstein.Model
