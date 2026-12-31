import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.GeneralParamModel
set_option autoImplicit false
set_option linter.unusedSectionVars false -- shared parameterized model context
namespace ClassicalBuchholz.GeneralNumeric.ModelSyntax
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
variable {M : Type} [Ops M] [Model M] [TagInput M]
attribute [local instance] Classical.propDecidable

def checkG (n t i : M) := at3 (GeneralNumeric.generatorCheck (TagInput.cmp (M:=M))) n t i
def dom (i t : M) := at2 (GeneralNumeric.OPR (TagInput.cmp (M:=M))) i t
def headGood (i a t : M) := at3 (GeneralNumeric.headPR (TagInput.cmp (M:=M))) i a t
def legal (t : M) := at1 (GeneralNumeric.legalPR (TagInput.cmp (M:=M)) (TagInput.valid (M:=M))) t

theorem checkGZero (t i : M) : checkG Z t i=Aperture.PRA.O := by
  unfold checkG at3 GeneralNumeric.generatorCheck
  rw [Equations.recZ,incE,Equations.zero]
  rfl

theorem checkGStep (n t i : M) :
    checkG (S n) t i =
      if checkG n t i=Z then Z
      else if gMem i t n=Z then Aperture.PRA.O else compare n t := by
  unfold checkG at3 GeneralNumeric.generatorCheck
  rw [Equations.recS]
  unfold GeneralNumeric.generatorCheckStep
  simp only [chooseE,threeE,twoE,Equations.proj,push,Fin.cases_zero,
    show (1:Fin 4)=Fin.succ 0 by rfl,show (2:Fin 4)=Fin.succ (Fin.succ 0) by rfl,
    show (3:Fin 4)=Fin.succ (Fin.succ (Fin.succ 0)) by rfl,Fin.cases_succ,Equations.zero,incE]
  change cond (checkG n t i) Z (cond (gMem i t n) Aperture.PRA.O (compare n t))=
    if checkG n t i=Z then Z else if gMem i t n=Z then Aperture.PRA.O else compare n t
  by_cases h : checkG n t i=Z
  · rw [h,condZ,ite_eq_left rfl]
  · rw [condNZ h,ite_eq_right h]
    by_cases g : gMem i t n=Z
    · rw [g,condZ,ite_eq_left rfl]
    · rw [condNZ g,ite_eq_right g]

theorem domCheck (i t : M) : dom i t=checkG (S t) t i := by
  unfold dom GeneralNumeric.OPR at2
  rw [threeE,incE,Equations.proj,Equations.proj]
  rfl

theorem headGoodZero (i a : M) : headGood i a Z=Aperture.PRA.O := by
  unfold headGood GeneralNumeric.headPR at3
  simp only [chooseE,Equations.proj,push,Fin.cases_zero,Fin.cases_succ,
    show (2:Fin 3)=Fin.succ (Fin.succ 0) by rfl,condZ,incE,Equations.zero]
  rfl

theorem headGoodNode (i j a b t : M) :
    headGood i a (node j b t) =
      if tagBefore j i then Aperture.PRA.O else if i=j then
        if a=b then Aperture.PRA.O else compare b a else Z := by
  unfold headGood GeneralNumeric.headPR at3
  simp only [chooseE,Equations.proj,push,Fin.cases_zero,Fin.cases_succ,
    show (2:Fin 3)=Fin.succ (Fin.succ 0) by rfl,node,condS]
  rw [tagIfM]
  simp only [oneE,fE,Equations.proj,predE,predS,fstPair,push,Fin.cases_zero,Fin.cases_succ]
  by_cases h : tagBefore j i
  · rw [ite_eq_left h,ite_eq_left h,incE,Equations.zero]; rfl
  · rw [ite_eq_right h,ite_eq_right h,eqIfE']
    simp only [oneE,fE,Equations.proj,predE,predS,fstPair,push,Fin.cases_zero,Fin.cases_succ]
    by_cases e : i=j
    · subst j
      rw [ite_eq_left rfl,ite_eq_left rfl,eqIfE']
      simp only [oneE,fE,gE,Equations.proj,predE,predS,fstPair,sndPair,push,Fin.cases_zero,show (1:Fin 3)=Fin.succ 0 by rfl,Fin.cases_succ]
      by_cases he : a=b
      · rw [ite_eq_left he,ite_eq_left he,incE,Equations.zero]; rfl
      · rw [ite_eq_right he,ite_eq_right he,twoE]
        simp only [oneE,fE,gE,Equations.proj,predE,predS,fstPair,sndPair,push,Fin.cases_zero,Fin.cases_succ]
        rfl
    · rw [ite_eq_right e,ite_eq_right e,Equations.zero]

theorem legalBodyRec (t : M) :
    legal t=at2 (GeneralNumeric.legalBody (TagInput.cmp (M:=M)) (TagInput.valid (M:=M))) t (at1 (ParameterFreeReaders.Buchholz.tablePR (GeneralNumeric.legalBody (TagInput.cmp (M:=M)) (TagInput.valid (M:=M)))) t) := by
  unfold legal GeneralNumeric.legalPR at1
  rw [twoE,oneE,Equations.proj]
  rfl

theorem legalZero : legal (Z:M)=Aperture.PRA.O := by
  rw [legalBodyRec]
  unfold GeneralNumeric.legalBody at2
  simp only [chooseE,Equations.proj,push,Fin.cases_zero,condZ,incE,Equations.zero]
  rfl

theorem legalNode (i a t : M) :
    legal (node i a t) =
      if ¬tagAdmitted i then Z else if legal a=Z then Z else if legal t=Z then Z else
        if dom i a=Z then Z else headGood i a t := by
  rw [legalBodyRec]
  unfold GeneralNumeric.legalBody at2
  simp only [chooseE,Equations.proj,push,Fin.cases_zero,
    node,condS]
  rw [eqIfE']
  simp only [oneE,fE,Equations.proj,push,Fin.cases_zero,predE,predS,fstPair,
    incE,Equations.zero]
  by_cases hi : tagAdmitted i
  · have hi' : at1 (TagInput.valid (M:=M)) i = S Z := hi
    rw [ite_eq_left hi',ite_eq_right (not_not.mpr hi)]
    simp only [chooseE,tableLookupM,oneE,fE,gE,Equations.proj,push,Fin.cases_zero,Fin.cases_succ,
      show (1:Fin 2)=Fin.succ 0 by rfl,predE,predS,fstPair,sndPair,Equations.zero]
    have aentry : slot (pairN i (pairN a t)⊖ₚa) (at1 (ParameterFreeReaders.Buchholz.tablePR (GeneralNumeric.legalBody (TagInput.cmp (M:=M)) (TagInput.valid (M:=M)))) (node i a t))=legal a := by
      rw [legalBodyRec]
      simpa only [node,predS] using tableEntryM (GeneralNumeric.legalBody (TagInput.cmp (M:=M)) (TagInput.valid (M:=M))) (node i a t) a (nodeArg i a t)
    have tentry : slot (pairN i (pairN a t)⊖ₚt) (at1 (ParameterFreeReaders.Buchholz.tablePR (GeneralNumeric.legalBody (TagInput.cmp (M:=M)) (TagInput.valid (M:=M)))) (node i a t))=legal t := by
      rw [legalBodyRec]
      simpa only [node,predS] using tableEntryM (GeneralNumeric.legalBody (TagInput.cmp (M:=M)) (TagInput.valid (M:=M))) (node i a t) t (nodeTail i a t)
    change cond (slot (pairN i (pairN a t)⊖ₚa) (at1 (ParameterFreeReaders.Buchholz.tablePR (GeneralNumeric.legalBody (TagInput.cmp (M:=M)) (TagInput.valid (M:=M)))) (node i a t))) Z _=_
    rw [aentry]
    by_cases ha : legal a=Z
    · rw [ha,condZ,ite_eq_left rfl]
    · rw [condNZ ha,ite_eq_right ha]
      change cond (slot (pairN i (pairN a t)⊖ₚt) (at1 (ParameterFreeReaders.Buchholz.tablePR (GeneralNumeric.legalBody (TagInput.cmp (M:=M)) (TagInput.valid (M:=M)))) (node i a t))) Z _=_
      rw [tentry]
      by_cases ht : legal t=Z
      · rw [ht,condZ,ite_eq_left rfl]
      · rw [condNZ ht,ite_eq_right ht]
        simp only [twoE,threeE,oneE,fE,gE,Equations.proj,push,Fin.cases_zero,
          predE,predS,fstPair,sndPair]
        change cond (dom i a) Z (headGood i a t)=_
        by_cases h : dom i a=Z
        · rw [h,condZ,ite_eq_left rfl]
        · rw [condNZ h,ite_eq_right h]

  · have hi' : ¬at1 (TagInput.valid (M:=M)) i = S Z := hi
    rw [ite_eq_right hi',ite_eq_left hi]

#print axioms checkGStep
#print axioms legalNode
end ClassicalBuchholz.GeneralNumeric.ModelSyntax
