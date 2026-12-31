import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.GeneralParamModel
set_option autoImplicit false
set_option linter.unusedSectionVars false -- shared parameterized model context
namespace ClassicalBuchholz.GeneralNumeric.ModelSyntax
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
variable {M : Type} [Ops M] [Model M] [TagInput M]
attribute [local instance] Classical.propDecidable
open ParameterFreeReaders.Buchholz (three four table2PR)

/-- For each word principal, stop at the first index at most i.
Collect its pair (index, argument) as a frontier item. Larger tags
are transparent. -/
def exposeBody (cmp : PR 2) : PR 4 :=
  let n : PR 4 := .proj 0
  let w : PR 4 := .proj 1
  let i : PR 4 := .proj 2
  let r : PR 4 := .proj 3
  let j := one first (one pred n)
  let a := one first (one second (one pred n))
  let t := one second (one second (one pred n))
  let yes := inc (.zero : PR 4)
  chooseZero n .zero
    (chooseZero (ParameterFreeReaders.Buchholz.tableLookup n t w)
      (tagIf cmp i j (ParameterFreeReaders.Buchholz.tableLookup n a w)
        (eqIf (pair j a) r yes .zero)) yes)

def exposePR (cmp : PR 2) : PR 3 :=
  let n : PR 3 := .proj 0
  let i : PR 3 := .proj 1
  let r : PR 3 := .proj 2
  four (exposeBody cmp) n (three (table2PR (exposeBody cmp)) n i r) i r

def expose (i t r : M) := at3 (exposePR (TagInput.cmp (M:=M))) t i r

theorem exposeCourse (i t r : M) : expose i t r=course2M (exposeBody (TagInput.cmp (M:=M))) t i r := by
  unfold expose exposePR at3 course2M
  rw [fourE,threeE]
  simp only [Equations.proj,push,Fin.cases_zero,show (1:Fin 3)=Fin.succ 0 by rfl,
    show (2:Fin 3)=Fin.succ (Fin.succ 0) by rfl,Fin.cases_succ]
  rfl

theorem exposeZero (i r : M) : expose i Z r=Z := by
  rw [exposeCourse]
  unfold course2M at4 exposeBody
  simp only [chooseE,Equations.proj,push,Fin.cases_zero,condZ,Equations.zero]

theorem exposeNode (i j a t r : M) :
    expose i (node j a t) r =
      if expose i t r=Z then if tagBefore i j then expose i a r
        else if pairN j a=r then Aperture.PRA.O else Z
      else Aperture.PRA.O := by
  rw [exposeCourse]
  unfold course2M at4 exposeBody
  simp only [chooseE,tableLookupM,oneE,gE,Equations.proj,push,Fin.cases_zero,
    show (1:Fin 4)=Fin.succ 0 by rfl,show (2:Fin 4)=Fin.succ (Fin.succ 0) by rfl,
    show (3:Fin 4)=Fin.succ (Fin.succ (Fin.succ 0)) by rfl,Fin.cases_succ,node,
    condS,predE,predS,sndPair]
  change cond (slot (pairN j (pairN a t)⊖ₚt) (table2M (exposeBody (TagInput.cmp (M:=M))) (node j a t) i r)) _ _=_
  have entry : slot (pairN j (pairN a t)⊖ₚt) (table2M (exposeBody (TagInput.cmp (M:=M))) (node j a t) i r)=expose i t r := by
    rw [exposeCourse]
    simpa only [node,predS] using table2Entry (exposeBody (TagInput.cmp (M:=M))) t (node j a t) i r (nodeTail j a t)
  rw [entry]
  by_cases ht : expose i t r=Z
  · rw [ht,condZ,ite_eq_left rfl,tagIfM]
    simp only [oneE,fE,Equations.proj,push,Fin.cases_zero,Fin.cases_succ,predE,predS,fstPair]
    by_cases hj : tagBefore i j
    · rw [ite_eq_left hj,ite_eq_left hj,tableLookupM]
      simp only [oneE,fE,gE,Equations.proj,push,Fin.cases_zero,Fin.cases_succ,predE,predS,fstPair,sndPair]
      change slot (pairN j (pairN a t)⊖ₚa) (table2M (exposeBody (TagInput.cmp (M:=M))) (node j a t) i r)=_
      rw [exposeCourse]
      simpa only [node,predS] using table2Entry (exposeBody (TagInput.cmp (M:=M))) a (node j a t) i r (nodeArg j a t)
    · rw [ite_eq_right hj,ite_eq_right hj,eqIfE']
      simp only [pairE,oneE,fE,gE,Equations.proj,push,Fin.cases_zero,Fin.cases_succ,predE,predS,fstPair,sndPair]
      by_cases e : pairN j a=r
      · rw [ite_eq_left e,ite_eq_left e,incE,Equations.zero]; rfl
      · rw [ite_eq_right e,ite_eq_right e,Equations.zero]
  · rw [condNZ ht,ite_eq_right ht,incE,Equations.zero]; rfl

#print axioms exposeNode
end ClassicalBuchholz.GeneralNumeric.ModelSyntax
