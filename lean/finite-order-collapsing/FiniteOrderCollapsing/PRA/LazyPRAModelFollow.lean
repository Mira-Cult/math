import FiniteOrderCollapsing.PRA.LazyPRAModelCost
set_option linter.unusedSimpArgs false
namespace FiniteTrace.LazyNumeric
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
attribute [local instance] Classical.propDecidable
noncomputable section
variable {M : Type} [Ops M] [Model M]

def followItemPR : PR 2 :=
  let mark : PR 2 := .proj 0
  let c : PR 2 := .proj 1
  chooseZero c .zero (three nextPR (one pred c) (field 1 mark) (field 2 mark))
theorem followItemE (a c : M) : at2 followItemPR a c=
    if c=Z then Z else nextM (P c) (fieldM 1 a) (fieldM 2 a) := by
  unfold at2 followItemPR
  simp only [chooseE,condIf,threeE,oneE,predE,fieldE',Equations.proj,Equations.zero,push,
    Fin.cases_zero,show (1:Fin 2)=Fin.succ 0 by rfl,Fin.cases_succ]
  rfl
theorem followStepE (s : M) : at1 followStepPR s =
  if F s=Z then s else pairN (tail (F s)) (if G s=Z then Z else nextM (P (G s)) (fieldM 1 (head (F s))) (fieldM 2 (head (F s)))) := by
  unfold at1 followStepPR
  simp only [chooseE,condIf,oneE,threeE,predE,fieldE',Equations.proj,Equations.zero,push,
    Fin.cases_zero,fE,gE,pairE,headE,tailE]
  rfl
theorem followFoldEq : FoldEquation (M:=M) followStepPR followItemPR := by
  intro s;rw [followStepE,followItemE]
theorem followFoldM (c p : M) : followM c p=foldM followStepPR p c := by
  unfold followM at2 followPR
  simp only [oneE,gE,twoE,iterE,pairE,Equations.proj,push,Fin.cases_zero,show (1:Fin 2)=Fin.succ 0 by rfl,Fin.cases_succ]
  rfl
theorem followNilM (c : M) : followM c Z=c := by rw [followFoldM,foldNilM]
theorem followConsM (c a p : M) :
    followM c (consN a p)=followM (at2 followItemPR a c) p := by
  rw [followFoldM,followFoldM,foldConsM followFoldEq]
theorem followAppendM (c p q : M) :
    followM c (appendM p q)=followM (followM c p) q := by
  simp only [followFoldM];rw [foldAppendM followFoldEq]
theorem followSlotM (c p i r : M) :
    followM c (prefixSlotM p i r)=if followM c p=Z then Z else nextM (P (followM c p)) i r := by
  unfold prefixSlotM
  rw [followAppendM,followConsM,followNilM,followItemE]
  simp only [fieldNodeListM,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some]

theorem checkE (c p r : M) :
    checkM c p r=if followM (S c) p=Z then Z else leafM (P (followM (S c) p)) r := by
  unfold checkM at3 checkPR
  simp only [chooseE,condIf,twoE,oneE,incE,predE,Equations.proj,Equations.zero,push,Fin.cases_zero,
    show (1:Fin 3)=Fin.succ 0 by rfl,show (2:Fin 3)=Fin.succ (Fin.succ 0) by rfl,Fin.cases_succ]
  rfl

theorem markerLegalE (m p r : M) : at2 markerLegalPR m (posM p r)=checkM (rootCostM m) p r := by
  unfold at2 markerLegalPR
  simp only [threeE,mkPRE,List.map_cons,List.map_nil,fieldE',Equations.proj,push,Fin.cases_zero,
    show (1:Fin 2)=Fin.succ 0 by rfl,Fin.cases_succ,posM,fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
  rfl

theorem checkAcceptM {c p r d : M} (h : followM (S c) p=S d) (hl : leafM d r=O) :
    checkM c p r=O := by rw [checkE,h,predS,ite_eq_right (Equations.nz _),hl]

theorem takeSlotM {c p i r d d' : M} (h : followM (S c) p=S d) (hn : nextM d i r=S d') :
    followM (S c) (prefixSlotM p i r)=S d' := by rw [followSlotM,h,predS,ite_eq_right (Equations.nz _),hn]

theorem finishFoldEq : FoldEquation (M:=M) finishStepPR finishOnePR := by intro s;rw [finishStepE]
theorem finishFoldM (p a : M) : finishM p a=foldM finishStepPR p a := by rw [finishE,foldM,foldStateM]
theorem finishNilM (a : M) : finishM Z a=a := by rw [finishFoldM,foldNilM]
theorem finishConsM (p s a : M) : finishM (consN s p) a=finishM p (at2 finishOnePR s a) := by
  rw [finishFoldM,finishFoldM,foldConsM finishFoldEq]
theorem finishAppendM (p q a : M) : finishM (appendM p q) a=finishM q (finishM p a) := by simp only [finishFoldM];rw [foldAppendM finishFoldEq]

#print axioms followSlotM
#print axioms markerLegalE
#print axioms checkAcceptM
#print axioms finishAppendM
end
end FiniteTrace.LazyNumeric

