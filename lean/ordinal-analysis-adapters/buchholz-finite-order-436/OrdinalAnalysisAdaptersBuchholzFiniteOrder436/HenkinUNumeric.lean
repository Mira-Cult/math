import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinUNumericLegal
set_option autoImplicit false
open scoped Classical
namespace FiniteOrderAnalysis.HenkinRelativeWordOrder
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinPRAModel FiniteOrderAnalysis.HenkinNumericRecursion
open FiniteOrderAnalysis.HenkinBoundedPR
open ClassicalBuchholz.FullObject.Compare
open ClassicalBuchholz.FullNumeric.ModelSyntax
open ParameterFreeReaders.Buchholz (three)
open scoped Aperture.PRA.Packed
noncomputable section
variable {B : Base}
namespace Literal

open Aperture.Code in
def boundCheck : PR 3 :=
  let q : PR 3 := .proj 0
  let i : PR 3 := .proj 1
  let w : PR 3 := .proj 2
  let yes := inc (.zero : PR 3)
  eqIf (three boundPR w i q) yes .zero yes

open Aperture.Code in
def boundedPR : PR 2 := three (allBeforePR boundCheck) (.proj 1) (.proj 0) (.proj 1)

open Aperture.Code in
def supportPR : PR 2 :=
  let p : PR 2 := .proj 0
  let t : PR 2 := .proj 1
  let w := one second t
  chooseZero w .zero (three externalPR (one pred w) .zero p)

open Aperture.Code in
def validPR (r : PR 3) : PR 2 :=
  let p : PR 2 := .proj 0
  let t : PR 2 := .proj 1
  let i := one first t
  let w := one second t
  let a := one pred w
  let yes := inc (.zero : PR 2)
  chooseZero i .zero (chooseZero w yes
    (eqIf (two (legalPR r) p a) yes (two boundedPR i a) .zero))

open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows in
theorem boundCheckEval (q i w : Q B) : at3 boundCheck q i w=
    if at3 boundPR w i q=O then Z else O := by
  unfold boundCheck at3
  simp only [eqIfE',threeE,incE,Equations.zero,Equations.proj,Aperture.PRA.push,
    Fin.cases_zero,Fin.cases_succ,show (1:Fin 3)=Fin.succ 0 by rfl,
    show (2:Fin 3)=Fin.succ (Fin.succ 0) by rfl]
  rfl

theorem boundedExact (K : (boundSpec B).Scan) (i w : Q B) :
    bounded K i w↔Aperture.PRA.at2 boundedPR i w=Aperture.PRA.O := by
  let args : Fin 2→Q B := Aperture.PRA.push i (Aperture.PRA.push w Fin.elim0)
  have oe : (Aperture.PRA.O : Q B)=S 0 := by unfold Aperture.PRA.O;rw [succExact,zeroExact]
  have nz : (Aperture.PRA.Z : Q B)≠Aperture.PRA.O := by rw [zeroExact,oe];exact (S_ne_zero _).symm
  have allE := (allExact boundCheck args w).2
  have av : Aperture.PRA.at2 boundedPR i w=allValue boundCheck w args := by
    unfold Aperture.PRA.at2 boundedPR
    rw [threeE]
    simp only [Aperture.PRA.Equations.proj,Aperture.PRA.push,Fin.cases_zero,Fin.cases_succ,
      show (1:Fin 2)=Fin.succ 0 by rfl]
    rfl
  rw [av,oe,allE]
  have localExact (q : Q B) : val boundCheck q args=S 0↔¬K.contains i w q := by
    change Aperture.PRA.at3 boundCheck q i w=S 0↔_
    rw [boundCheckEval,←oe,←boundExact K w i q]
    by_cases h:K.contains i w q <;> simp [h,nz]
  unfold bounded
  constructor
  · intro h q _
    exact (localExact q).mpr (fun hq=>h ⟨q,hq⟩)
  · intro h ⟨q,hq⟩
    exact (localExact q).mp (h q (tagBound K hq)) hq

open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows in
theorem condExact (x y z : Q B) : Aperture.PRA.cond x y z=if x=0 then y else z := by
  by_cases h:x=0
  · rw [h,ite_eq_left rfl,←zeroExact B,condZ]
  · rw [ite_eq_right h,condNZ (fun e=>h (e.trans (zeroExact B)))]

open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows in
theorem supportEval (p t : Q B) :
    at2 supportPR p t=if right t=0 then 0 else at3 externalPR (previous (right t)) 0 p := by
  unfold at2 supportPR
  simp only [chooseE,threeE,Equations.zero,oneE,gE,predE,Equations.proj,Aperture.PRA.push,
    Fin.cases_zero,Fin.cases_succ,show (1:Fin 2)=Fin.succ 0 by rfl,condExact,zeroExact]
  rfl

theorem supportExact (E : (extSpec B).Scan) (p t : Q B) :
    Combined.USupport E p t↔Aperture.PRA.at2 supportPR p t=Aperture.PRA.O := by
  rw [supportEval]
  unfold Combined.USupport
  have nz:(0:Q B)≠Aperture.PRA.O := by unfold Aperture.PRA.O;rw [succExact,zeroExact];exact (S_ne_zero _).symm
  by_cases h:right t=0
  · simp [h,nz]
  · simp [h,externalExact E]

theorem supportBound (E : (extSpec B).Scan) (p t : Q B) (h : Combined.USupport E p t) : p<t := by
  exact Numerics.le_trans (Numerics.lt_trans (extBound E h.2)
    (HenkinCollapseInsertion.prevLT (right t) h.1)) (ExposureTables.rightLe t)

open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows in
theorem validEval (r : PR 3) (p t : Q B) :
    at2 (validPR r) p t=
      if left t=0 then 0 else if right t=0 then O else
      if at2 (legalPR r) p (previous (right t))=O then at2 boundedPR (left t) (previous (right t)) else 0 := by
  unfold at2 validPR
  simp only [chooseE,eqIfE',twoE,incE,Equations.zero,oneE,fE,gE,predE,Equations.proj,
    Aperture.PRA.push,Fin.cases_zero,Fin.cases_succ,show (1:Fin 2)=Fin.succ 0 by rfl,
    condExact,succExact,zeroExact]
  have oe : (O : Q B)=Numerics.S 0 := by unfold O;rw [succExact,zeroExact]
  rw [oe]
  rfl

theorem validExact (T : ExposureTables B) (K : (boundSpec B).Scan) (E : (extSpec B).Scan)
    (r : PR 3) (H : Nat) (p : Q B) (lin : RelativeCompare.LinearBase (BaseRel (B:=B) H))
    (base : ∀ a b,BaseRel H a b↔Aperture.PRA.at3 r p a b=Aperture.PRA.O) (t : Q B) :
    UValid T K H t↔Aperture.PRA.at2 (validPR r) p t=Aperture.PRA.O := by
  obtain ⟨C,hc⟩:=compareExists (B:=B) H
  obtain ⟨L,hl⟩:=legalExists T hc
  rw [uValidExact T K E hc hl,validEval]
  unfold rawValid
  have nz:(0:Q B)≠Aperture.PRA.O := by unfold Aperture.PRA.O;rw [succExact,zeroExact];exact (S_ne_zero _).symm
  rw [legalExact T hc hl r p lin base,boundedExact K]
  by_cases h:left t=0
  · simp [h,nz]
  · by_cases g:right t=0
    · simp [h,g]
    · by_cases l:Aperture.PRA.at2 (legalPR r) p (previous (right t))=Aperture.PRA.O
      · simp [h,g,l]
      · simp [h,g,l,nz]

def uNumeric (T : ExposureTables B) (K : (boundSpec B).Scan) (E : (extSpec B).Scan) :
    NumericInterpretation (uParameter T K E) where
  supportCode:=supportPR
  validCode:=validPR
  beforeCode:=labelBeforePR
  supportExact:=supportExact E
  supportBound:=supportBound E
  validExact:=validExact T K E
  beforeExact:=fun r _ p lin eq=>labelBeforeExact E r p lin eq

#print axioms uNumeric
end Literal
end
end FiniteOrderAnalysis.HenkinRelativeWordOrder

