import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinUNumeric
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace ClassicalBuchholz.RelativeNumeric.ModelSyntax
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open ParameterFreeReaders.Buchholz (three four table2PR tableLookup)
open ClassicalBuchholz.FullNumeric.ModelSyntax
open FiniteOrderAnalysis.HenkinRelativeWordOrder.Literal
open scoped Aperture.PRA.Packed
noncomputable section
variable {M : Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

theorem condIte (x y z : M) : cond x y z=if x=Z then y else z := by
  by_cases h:x=Z
  · rw [h,condZ,ite_eq_left rfl]
  · rw [condNZ h,ite_eq_right h]

theorem validPair (r : PR 3) (p i w : M) :
    at2 (validPR r) p (pairN i w)=
      if i=Z then Z else if w=Z then O else
        if at2 (legalPR r) p (P w)=O then at2 boundedPR i (P w) else Z := by
  unfold at2 validPR
  simp only [chooseE,eqIfE',twoE,incE,Equations.zero,oneE,fE,gE,predE,Equations.proj,
    Aperture.PRA.push,Fin.cases_zero,Fin.cases_succ,show (1:Fin 2)=Fin.succ 0 by rfl,
    condIte,fstPair,sndPair]
  rfl

theorem supportPair (p i w : M) :
    at2 supportPR p (pairN i w)=if w=Z then Z else at3 externalPR (P w) Z p := by
  unfold at2 supportPR
  simp only [chooseE,threeE,Equations.zero,oneE,gE,predE,Equations.proj,Aperture.PRA.push,
    Fin.cases_zero,Fin.cases_succ,show (1:Fin 2)=Fin.succ 0 by rfl,condIte,sndPair]

theorem labelBeforePair (r : PR 3) (p i j a b : M) :
    at3 (labelBeforePR r) p (pairN i a) (pairN j b)=
      if i <ₚ j then O else if i=j then
        if a=Z then Z else if b=Z then O else compare r p (P a) (P b)
      else Z := by
  unfold at3 labelBeforePR
  rw [ltIfM]
  simp only [eqIfE',chooseE,incE,Equations.zero,oneE,fE,gE,predE,
    Equations.proj,Aperture.PRA.push,Fin.cases_zero,Fin.cases_succ,
    show (1:Fin 3)=Fin.succ 0 by rfl,show (2:Fin 3)=Fin.succ (Fin.succ 0) by rfl,
    threeE,fstPair,sndPair,condIte]
  rfl

theorem boundCheckM (q i w : M) : at3 boundCheck q i w=if at3 boundPR w i q=O then Z else O := by
  unfold at3 boundCheck
  simp only [eqIfE',threeE,incE,Equations.zero,Equations.proj,Aperture.PRA.push,
    Fin.cases_zero,Fin.cases_succ,show (1:Fin 3)=Fin.succ 0 by rfl,
    show (2:Fin 3)=Fin.succ (Fin.succ 0) by rfl]
  rfl
#print axioms validPair
#print axioms supportPair
#print axioms labelBeforePair
end
end ClassicalBuchholz.RelativeNumeric.ModelSyntax
