import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinUNumericLegal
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

theorem headZero (r : PR 3) (p i a : M) : at4 (headPR r) p i a Z=O := by
  unfold at4 headPR
  rw [chooseE]
  simp only [Equations.proj,Aperture.PRA.push,Fin.cases_zero,Fin.cases_succ,
    show (3:Fin 4)=Fin.succ (Fin.succ (Fin.succ 0)) by rfl,condZ,incE,Equations.zero]
  rfl

theorem headNode (r : PR 3) (p i a j b t : M) :
    at4 (headPR r) p i a (node j b t)=
      if j <ₚ i then O else if j=i then if a=b then O else
        if j=Z then at3 r p b a else compare r p b a else Z := by
  unfold headPR at4
  simp only [chooseE,ltIfM,eqIfE',threeE,incE,Equations.zero,oneE,fE,gE,predE,
    Equations.proj,Aperture.PRA.push,Fin.cases_zero,Fin.cases_succ,
    show (1:Fin 4)=Fin.succ 0 by rfl,show (2:Fin 4)=Fin.succ (Fin.succ 0) by rfl,
    show (3:Fin 4)=Fin.succ (Fin.succ (Fin.succ 0)) by rfl]
  rw [condNZ (nodeNonzero _ _ _)]
  simp only [node,predS,fstPair,sndPair]
  by_cases h:j=Z
  · rw [h,condZ,ite_eq_left rfl]
    rfl
  · rw [condNZ h,ite_eq_right h]
    rfl

theorem legalCourseM (r : PR 3) (p n : M) :
    at2 (legalPR r) p n=course2M (legalBody r) n p Z := by
  unfold at2 legalPR course2M
  rw [fourE,threeE]
  simp only [Equations.proj,Aperture.PRA.push,Fin.cases_zero,Fin.cases_succ,
    show (1:Fin 2)=Fin.succ 0 by rfl,Equations.zero]
  rfl

theorem legalBodyM (r : PR 3) (n row p unused : M) :
    at4 (legalBody r) n row p unused=
      if n=Z then O else
      if slot (P n⊖ₚPacked.G (Packed.G (P n))) row=O then
        if at4 (headPR r) p (Packed.F (P n)) (Packed.F (Packed.G (P n))) (Packed.G (Packed.G (P n)))=O then
          if Packed.F (P n)=Z then O else
          if slot (P n⊖ₚPacked.F (Packed.G (P n))) row=O then
            at3 (allGenPR r) p (Packed.F (P n)) (Packed.F (Packed.G (P n))) else Z
        else Z
      else Z := by
  unfold at4 legalBody
  simp only [chooseE,eqIfE',tableLookupM,fourE,threeE,incE,Equations.zero,oneE,fE,gE,predE,
    Equations.proj,Aperture.PRA.push,Fin.cases_zero,Fin.cases_succ,
    show (1:Fin 4)=Fin.succ 0 by rfl,show (2:Fin 4)=Fin.succ (Fin.succ 0) by rfl,
    show (3:Fin 4)=Fin.succ (Fin.succ (Fin.succ 0)) by rfl]
  by_cases h:n=Z
  · rw [h,condZ,ite_eq_left rfl]
    rfl
  · rw [condNZ h,ite_eq_right h]
    by_cases h':Packed.F (P n)=Z
    · rw [h',condZ,ite_eq_left rfl]
      rfl
    · rw [condNZ h',ite_eq_right h']
      rfl

theorem legalZero (r : PR 3) (p : M) : at2 (legalPR r) p Z=O := by
  rw [legalCourseM]
  unfold course2M
  rw [legalBodyM,ite_eq_left rfl]

theorem legalNode (r : PR 3) (p i a t : M) :
    at2 (legalPR r) p (node i a t)=
      if at2 (legalPR r) p t=O then
        if at4 (headPR r) p i a t=O then
          if i=Z then O else
          if at2 (legalPR r) p a=O then at3 (allGenPR r) p i a else Z
        else Z
      else Z := by
  rw [legalCourseM]
  unfold course2M
  rw [legalBodyM,ite_eq_right (nodeNonzero _ _ _)]
  have hT:=table2Entry (legalBody r) t (node i a t) p Z (nodeTail i a t)
  have hA:=table2Entry (legalBody r) a (node i a t) p Z (nodeArg i a t)
  rw [←legalCourseM] at hT hA
  simp only [node,predS,fstPair,sndPair] at hT hA ⊢
  rw [hT,hA]

#print axioms headNode
#print axioms legalNode
end
end ClassicalBuchholz.RelativeNumeric.ModelSyntax
