import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.GeneralModelCompare
import OrdinalAnalysisAdaptersBuchholzMathlib436.FullNumericFirstGenerator
import OrdinalAnalysisAdaptersBuchholzMathlib436.FullNumericLegal
set_option autoImplicit false
set_option linter.unusedSectionVars false -- shared parameterized model context
namespace ClassicalBuchholz.GeneralNumeric.ModelSyntax
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
variable {M : Type} [Ops M] [Model M] [TagInput M]
attribute [local instance] Classical.propDecidable
open ParameterFreeReaders.Buchholz (three four table2PR table2Body)

def at4 (f : PR 4) (a b c d : M) := eval f (push a (push b (push c (push d Fin.elim0))))

theorem threeE {n : Nat} (f : PR 3) (a b c : PR n) (v : Fin n→M) :
    eval (three f a b c) v=at3 f (eval a v) (eval b v) (eval c v) := by
  unfold three at3
  rw [Equations.comp]
  congr 1
  funext i
  exact Fin.cases rfl (fun j=>Fin.cases rfl (fun k=>Fin.cases rfl (fun l=>Fin.elim0 l) k) j) i

theorem fourE {n : Nat} (f : PR 4) (a b c d : PR n) (v : Fin n→M) :
    eval (four f a b c d) v=at4 f (eval a v) (eval b v) (eval c v) (eval d v) := by
  unfold four at4
  rw [Equations.comp]
  congr 1
  funext i
  exact Fin.cases rfl (fun j=>Fin.cases rfl (fun k=>Fin.cases rfl (fun l=>Fin.cases rfl (fun w=>Fin.elim0 w) l) k) j) i

def table2M (s : PR 4) (n i u : M) := at3 (table2PR s) n i u
def course2M (s : PR 4) (n i u : M) := at4 s n (table2M s n i u) i u

theorem table2Succ (s : PR 4) (n i u : M) :
    table2M s (S n) i u=consN (course2M s n i u) (table2M s n i u) := by
  unfold table2M course2M at3 table2PR table2Body
  rw [Equations.recS,incE,pairE,fourE]
  simp only [Equations.proj,push,Fin.cases_zero,show (1:Fin 4)=Fin.succ 0 by rfl,
    show (2:Fin 4)=Fin.succ (Fin.succ 0) by rfl,
    show (3:Fin 4)=Fin.succ (Fin.succ (Fin.succ 0)) by rfl,Fin.cases_succ]
  rfl

theorem dropTable2 (s : PR 4) (k n i u : M) (h : k≤ₚn) :
    drop k (table2M s n i u)=table2M s (n⊖ₚk) i u := by
  revert h
  refine Model.induction (fun j=>j≤ₚn → drop j (table2M s n i u)=table2M s (n⊖ₚj) i u)
    (by unfold table2M drop; pra_matrix) ?_ ?_ k
  · intro _; rw [dropZ,subZ]
  · intro j ih hj
    rw [dropS,ih (leTrans (leStep _) hj),ltDiff hj,table2Succ,tailCons]

theorem slotTable2 (s : PR 4) (k n i u : M) (h : k<ₚn) :
    slot k (table2M s n i u)=course2M s (n⊖ₚS k) i u := by
  unfold slot
  rw [dropTable2 s k n i u (leTrans (leStep _) h),ltDiff h,table2Succ,headCons]

theorem table2Entry (s : PR 4) (q n i u : M) (h : q<ₚn) :
    slot (P n⊖ₚq) (table2M s n i u)=course2M s q i u := by
  have hz : n≠Z := fun e=>noSuccZ _ (e ▸ h)
  have e : P n⊖ₚq=n⊖ₚS q := by rw [←pos hz,subSS,predS]
  rw [e,slotTable2 _ _ _ _ _ (reflectLt h),reflectTwice h]

def gMem (i t u : M) := at3 (GeneralNumeric.generatorPR (TagInput.cmp (M:=M))) t i u
def fMem (i t u : M) := at3 (GeneralNumeric.firstGeneratorPR (TagInput.cmp (M:=M))) t i u

theorem gMemCourse (i t u : M) : gMem i t u=course2M (GeneralNumeric.generatorBody (TagInput.cmp (M:=M))) t i u := by
  unfold gMem GeneralNumeric.generatorPR at3 course2M
  rw [fourE,threeE]
  simp only [Equations.proj,push,Fin.cases_zero,show (1:Fin 3)=Fin.succ 0 by rfl,
    show (2:Fin 3)=Fin.succ (Fin.succ 0) by rfl,Fin.cases_succ]
  rfl

theorem fMemCourse (i t u : M) : fMem i t u=course2M (GeneralNumeric.firstGeneratorBody (TagInput.cmp (M:=M))) t i u := by
  unfold fMem GeneralNumeric.firstGeneratorPR at3 course2M
  rw [fourE,threeE]
  simp only [Equations.proj,push,Fin.cases_zero,show (1:Fin 3)=Fin.succ 0 by rfl,
    show (2:Fin 3)=Fin.succ (Fin.succ 0) by rfl,Fin.cases_succ]
  rfl

theorem gMemZero (i u : M) : gMem i Z u=Z := by
  rw [gMemCourse]
  unfold course2M at4 GeneralNumeric.generatorBody
  simp only [chooseE,Equations.proj,push,Fin.cases_zero,condZ,Equations.zero]

theorem fMemZero (i u : M) : fMem i Z u=Z := by
  rw [fMemCourse]
  unfold course2M at4 GeneralNumeric.firstGeneratorBody
  simp only [chooseE,Equations.proj,push,Fin.cases_zero,condZ,Equations.zero]

theorem gMemNode (i j a t u : M) :
    gMem i (node j a t) u =
      if gMem i t u=Z then
        if tagBefore j i then Z else if a=u then Aperture.PRA.O else gMem i a u
      else Aperture.PRA.O := by
  rw [gMemCourse]
  unfold course2M at4 GeneralNumeric.generatorBody
  simp only [chooseE,tableLookupM,oneE,gE,Equations.proj,push,Fin.cases_zero,
    show (1:Fin 4)=Fin.succ 0 by rfl,show (2:Fin 4)=Fin.succ (Fin.succ 0) by rfl,
    show (3:Fin 4)=Fin.succ (Fin.succ (Fin.succ 0)) by rfl,Fin.cases_succ,node,
    condS,predE,predS,sndPair]
  change cond (slot (pairN j (pairN a t)⊖ₚt) (table2M (GeneralNumeric.generatorBody (TagInput.cmp (M:=M))) (node j a t) i u)) _ _=_
  have entry : slot (pairN j (pairN a t)⊖ₚt) (table2M (GeneralNumeric.generatorBody (TagInput.cmp (M:=M))) (node j a t) i u)=gMem i t u := by
    rw [gMemCourse]
    simpa only [node,predS] using table2Entry (GeneralNumeric.generatorBody (TagInput.cmp (M:=M))) t (node j a t) i u (nodeTail j a t)
  rw [entry]
  by_cases ht : gMem i t u=Z
  · rw [ht,condZ,ite_eq_left rfl,tagIfM]
    simp only [oneE,fE,Equations.proj,push,Fin.cases_zero,Fin.cases_succ,predE,predS,fstPair]
    by_cases hj : tagBefore j i
    · rw [ite_eq_left hj,ite_eq_left hj,Equations.zero]
    · rw [ite_eq_right hj,ite_eq_right hj,eqIfE']
      simp only [oneE,fE,gE,Equations.proj,push,Fin.cases_zero,Fin.cases_succ,predE,predS,fstPair,sndPair]
      by_cases he : a=u
      · rw [ite_eq_left he,ite_eq_left he,incE,Equations.zero]; rfl
      · rw [ite_eq_right he,ite_eq_right he,tableLookupM]
        simp only [oneE,fE,gE,Equations.proj,push,Fin.cases_zero,Fin.cases_succ,predE,predS,fstPair,sndPair]
        change slot (pairN j (pairN a t)⊖ₚa) (table2M (GeneralNumeric.generatorBody (TagInput.cmp (M:=M))) (node j a t) i u)=_
        rw [gMemCourse]
        simpa only [node,predS] using table2Entry (GeneralNumeric.generatorBody (TagInput.cmp (M:=M))) a (node j a t) i u (nodeArg j a t)
  · rw [condNZ ht,ite_eq_right ht,incE,Equations.zero]; rfl

theorem fMemNode (i j a t u : M) :
    fMem i (node j a t) u =
      if fMem i t u=Z then
        if j=i then (if a=u then Aperture.PRA.O else Z) else if tagBefore i j then fMem i a u else Z
      else Aperture.PRA.O := by
  rw [fMemCourse]
  unfold course2M at4 GeneralNumeric.firstGeneratorBody
  simp only [chooseE,tableLookupM,oneE,gE,Equations.proj,push,Fin.cases_zero,
    show (1:Fin 4)=Fin.succ 0 by rfl,show (2:Fin 4)=Fin.succ (Fin.succ 0) by rfl,
    show (3:Fin 4)=Fin.succ (Fin.succ (Fin.succ 0)) by rfl,Fin.cases_succ,node,
    condS,predE,predS,sndPair]
  change cond (slot (pairN j (pairN a t)⊖ₚt) (table2M (GeneralNumeric.firstGeneratorBody (TagInput.cmp (M:=M))) (node j a t) i u)) _ _=_
  have entry : slot (pairN j (pairN a t)⊖ₚt) (table2M (GeneralNumeric.firstGeneratorBody (TagInput.cmp (M:=M))) (node j a t) i u)=fMem i t u := by
    rw [fMemCourse]
    simpa only [node,predS] using table2Entry (GeneralNumeric.firstGeneratorBody (TagInput.cmp (M:=M))) t (node j a t) i u (nodeTail j a t)
  rw [entry]
  by_cases ht : fMem i t u=Z
  · rw [ht,condZ,ite_eq_left rfl,eqIfE']
    simp only [oneE,fE,Equations.proj,push,Fin.cases_zero,Fin.cases_succ,predE,predS,fstPair]
    by_cases hj : j=i
    · rw [ite_eq_left hj,ite_eq_left hj,eqIfE']
      simp only [oneE,fE,gE,Equations.proj,push,Fin.cases_zero,Fin.cases_succ,predE,predS,fstPair,sndPair]
      by_cases he : a=u
      · rw [ite_eq_left he,ite_eq_left he,incE,Equations.zero]; rfl
      · rw [ite_eq_right he,ite_eq_right he,Equations.zero]
    · rw [ite_eq_right hj,ite_eq_right hj,tagIfM]
      simp only [oneE,fE,Equations.proj,push,Fin.cases_zero,Fin.cases_succ,predE,predS,fstPair]
      by_cases hh : tagBefore i j
      · rw [ite_eq_left hh,ite_eq_left hh,tableLookupM]
        simp only [oneE,fE,gE,Equations.proj,push,Fin.cases_zero,Fin.cases_succ,predE,predS,fstPair,sndPair]
        change slot (pairN j (pairN a t)⊖ₚa) (table2M (GeneralNumeric.firstGeneratorBody (TagInput.cmp (M:=M))) (node j a t) i u)=_
        rw [fMemCourse]
        simpa only [node,predS] using table2Entry (GeneralNumeric.firstGeneratorBody (TagInput.cmp (M:=M))) a (node j a t) i u (nodeArg j a t)
      · rw [ite_eq_right hh,ite_eq_right hh,Equations.zero]
  · rw [condNZ ht,ite_eq_right ht,incE,Equations.zero]; rfl

#print axioms table2Entry
#print axioms gMemNode
#print axioms fMemNode
end ClassicalBuchholz.GeneralNumeric.ModelSyntax
