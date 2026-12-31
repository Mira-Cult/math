import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinRelativeNumericCompare
import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinUParameter
set_option autoImplicit false
open scoped Classical
namespace FiniteOrderAnalysis.HenkinRelativeWordOrder
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinPRAModel FiniteOrderAnalysis.HenkinNumericRecursion
open ClassicalBuchholz.FullObject.Compare
open Aperture.PRA (at2 at3)
open ParameterFreeReaders.Buchholz (three)
open scoped Aperture.PRA.Packed
noncomputable section
variable {B : Base}
namespace Literal
open Aperture.Code

def labelBeforePR (r : PR 3) : PR 3 :=
  let p : PR 3 := .proj 0
  let a : PR 3 := .proj 1
  let b : PR 3 := .proj 2
  let i := one first a
  let j := one first b
  let x := one second a
  let y := one second b
  let yes := inc (.zero : PR 3)
  ltIf i j yes (eqIf i j
    (chooseZero x .zero (chooseZero y yes
      (three (ClassicalBuchholz.RelativeNumeric.comparePR r) p (one pred x) (one pred y)))) .zero)

theorem labelBeforeEval (r : PR 3) (p a b : Q B) :
    at3 (labelBeforePR r) p a b =
      if left a < left b then Aperture.PRA.O else if left a=left b then
        if right a=0 then 0 else if right b=0 then Aperture.PRA.O else
          ClassicalBuchholz.RelativeNumeric.ModelSyntax.compare r p (previous (right a)) (previous (right b))
      else 0 := by
  unfold labelBeforePR at3
  rw [ClassicalBuchholz.RelativeNumeric.ModelSyntax.ltIfM]
  open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows in
  simp only [eqIfE',chooseE,incE,Equations.zero,oneE,fE,gE,predE,
    Equations.proj,Aperture.PRA.push,Fin.cases_zero,Fin.cases_succ,
    show (1:Fin 3)=Fin.succ 0 by rfl,show (2:Fin 3)=Fin.succ (Fin.succ 0) by rfl,
    ClassicalBuchholz.FullNumeric.ModelSyntax.threeE,packedLT,zeroExact]
  have ce (x y z : Q B) : Aperture.PRA.cond x y z=if x=0 then y else z := by
    by_cases h:x=0
    · rw [h,ite_eq_left rfl,←zeroExact B,Aperture.PRA.condZ]
    · rw [ite_eq_right h,Aperture.PRA.condNZ (fun e=>h (e.trans (zeroExact B)))]
  have oe : Aperture.PRA.S (0:Q B)=Aperture.PRA.O := by
    unfold Aperture.PRA.O
    rw [zeroExact]
  simp only [ce,oe,left,right,previous,ClassicalBuchholz.RelativeNumeric.ModelSyntax.compare]
  rfl

theorem labelBeforeExact {H : Nat} (E : (extSpec B).Scan) (r : PR 3) (p : Q B)
    (lin : RelativeCompare.LinearBase (BaseRel (B:=B) H))
    (base : ∀ a b,BaseRel H a b↔at3 r p a b=Aperture.PRA.O) (a b : Q B) :
    UBefore H a b↔at3 (labelBeforePR r) p a b=Aperture.PRA.O := by
  obtain ⟨C,hc⟩ := compareExists (B:=B) H
  rw [uBeforeExact E hc,labelBeforeEval]
  have eq:=relativePRExact (compareFrom hc) r p base lin.irrefl
  have nz:(0 : Q B)≠Aperture.PRA.O := by unfold Aperture.PRA.O;rw [succExact,zeroExact];exact (S_ne_zero _).symm
  unfold rawBefore
  have cmp : VGraph B C (previous (right a)) (previous (right b)) ↔
      ClassicalBuchholz.RelativeNumeric.ModelSyntax.compare r p (previous (right a)) (previous (right b))=Aperture.PRA.O :=
    eq _ _
  by_cases h:left a<left b
  · simp [h]
  · by_cases e:left a=left b
    · by_cases x:right a=0 <;> by_cases y:right b=0 <;> simp [e,x,y,nz,cmp,Numerics.not_lt (Numerics.le_refl (left b))]
    · simp [h,e,nz]
#print axioms labelBeforeExact
end Literal
end
end FiniteOrderAnalysis.HenkinRelativeWordOrder

