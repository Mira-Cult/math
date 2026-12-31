import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.FullParamModel
set_option autoImplicit false
namespace ClassicalBuchholz.RelativeNumeric
open Aperture.Bridge Aperture.Code
open ParameterFreeReaders.Buchholz (three four table2PR tableLookup)

def scanBody (take enter emit : PR 2) : PR 4 :=
  let n : PR 4 := .proj 0
  let row : PR 4 := .proj 1
  let i : PR 4 := .proj 2
  let q : PR 4 := .proj 3
  let n' := one pred n
  let j := one first n'
  let a := one first (one second n')
  let t := one second (one second n')
  let yes := inc (.zero : PR 4)
  let recT := tableLookup n t row
  let recA := tableLookup n a row
  chooseZero n .zero
    (eqIf recT yes yes
      (eqIf (two take i j) yes
        (eqIf (two emit j a) q yes
          (eqIf (two enter i j) yes recA .zero))
        (eqIf (two enter i j) yes recA .zero)))

def scanPR (take enter emit : PR 2) : PR 3 :=
  let n : PR 3 := .proj 0
  let i : PR 3 := .proj 1
  let q : PR 3 := .proj 2
  four (scanBody take enter emit) n (three (table2PR (scanBody take enter emit)) n i q) i q

namespace ModelSyntax
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open ClassicalBuchholz.FullNumeric.ModelSyntax
open scoped Aperture.PRA.Packed
variable {M : Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

def scan (take enter emit : PR 2) (n i q : M) := at3 (scanPR take enter emit) n i q
theorem scanCourse (take enter emit : PR 2) (n i q : M) :
    scan take enter emit n i q=course2M (scanBody take enter emit) n i q := by
  unfold scan scanPR at3 course2M
  rw [fourE,threeE]
  simp only [Equations.proj,Aperture.PRA.push,Fin.cases_zero,show (1:Fin 3)=Fin.succ 0 by rfl,
    show (2:Fin 3)=Fin.succ (Fin.succ 0) by rfl,Fin.cases_succ]
  rfl

theorem scanZero (take enter emit : PR 2) (i q : M) :
    scan take enter emit Z i q=Z := by
  rw [scanCourse]
  unfold course2M at4 scanBody
  simp only [chooseE,Equations.proj,Aperture.PRA.push,Fin.cases_zero,condZ,Equations.zero]

theorem scanBodyEval (take enter emit : PR 2) (n row i q : M) :
    at4 (scanBody take enter emit) n row i q=
      if n=Z then Z else
      let j:=Packed.F (P n)
      let a:=Packed.F (Packed.G (P n))
      let t:=Packed.G (Packed.G (P n))
      if slot (P n⊖ₚt) row=O then O else
      if at2 take i j=O then
        if at2 emit j a=q then O else
        if at2 enter i j=O then slot (P n⊖ₚa) row else Z
      else if at2 enter i j=O then slot (P n⊖ₚa) row else Z := by
  unfold at4 scanBody
  rw [chooseE]
  simp only [eqIfE',incE,Equations.zero,tableLookupM,twoE,oneE,fE,gE,predE,Equations.proj,
    Aperture.PRA.push,Fin.cases_zero,Fin.cases_succ,show (1:Fin 4)=Fin.succ 0 by rfl,
    show (2:Fin 4)=Fin.succ (Fin.succ 0) by rfl,
    show (3:Fin 4)=Fin.succ (Fin.succ (Fin.succ 0)) by rfl]
  by_cases h:n=Z
  · rw [h,condZ,ite_eq_left rfl]
  · rw [condNZ h,ite_eq_right h]
    rfl

theorem scanNode (take enter emit : PR 2) (i j a t q : M) :
    scan take enter emit (node j a t) i q =
      if scan take enter emit t i q=O then O else
      if at2 take i j=O ∧ at2 emit j a=q then O else
      if at2 enter i j=O then scan take enter emit a i q else Z := by
  rw [scanCourse]
  unfold course2M
  rw [scanBodyEval,ite_eq_right (nodeNonzero _ _ _)]
  have hT:=table2Entry (scanBody take enter emit) t (node j a t) i q (nodeTail j a t)
  have hA:=table2Entry (scanBody take enter emit) a (node j a t) i q (nodeArg j a t)
  rw [←scanCourse] at hT hA
  simp only [node,predS,fstPair,sndPair] at hT hA ⊢
  rw [hT,hA]
  by_cases h:scan take enter emit t i q=O
  · simp [h]
  · by_cases g:at2 take i j=O
    · by_cases e:at2 emit j a=q <;> simp [h,g,e]
    · simp [h,g]
#print axioms scanNode
end ModelSyntax
end ClassicalBuchholz.RelativeNumeric

