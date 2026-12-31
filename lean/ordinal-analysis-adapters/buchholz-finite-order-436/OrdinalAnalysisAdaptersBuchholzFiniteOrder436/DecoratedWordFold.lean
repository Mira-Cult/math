import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.RelativeNumericCompare
set_option autoImplicit false
namespace ClassicalBuchholz.DecoratedWordNumeric
open Aperture.Bridge Aperture.Code
open ParameterFreeReaders.Buchholz (three four table2PR tableLookup)

/-- Generic literal PR fold over a packed word. The recurrence is exposed
in every PRA model, so syntax-level word operations do not use a
standard-model recursion oracle. Base sees p, step sees p, head, tail, value. -/
def foldBody (base : PR 1) (step : PR 4) : PR 4 :=
  let n : PR 4 := .proj 0
  let w : PR 4 := .proj 1
  let p : PR 4 := .proj 2
  chooseZero n (one base p)
    (four step p (hd n) (tl n) (tableLookup n (tl n) w))

def foldPR (base : PR 1) (step : PR 4) : PR 2 :=
  let p : PR 2 := .proj 0
  let n : PR 2 := .proj 1
  four (foldBody base step) n (three (table2PR (foldBody base step)) n p .zero) p .zero

namespace ModelSyntax
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open ClassicalBuchholz.FullNumeric.ModelSyntax
open scoped Aperture.PRA.Packed
variable {M : Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

def fold (base : PR 1) (step : PR 4) (p w : M) := at2 (foldPR base step) p w

theorem foldCourse (base : PR 1) (step : PR 4) (p w : M) :
    fold base step p w=course2M (foldBody base step) w p Z := by
  unfold fold foldPR at2 course2M
  rw [fourE,threeE]
  simp only [Equations.proj,push,Fin.cases_zero,show (1:Fin 2)=Fin.succ 0 by rfl,
    Fin.cases_succ,Equations.zero]
  rfl

set_option linter.unusedSimpArgs false in
theorem foldZero (base : PR 1) (step : PR 4) (p : M) :
    fold base step p Z=at1 base p := by
  rw [foldCourse]
  unfold course2M at4 foldBody
  simp only [chooseE,oneE,Equations.proj,push,Fin.cases_zero,Fin.cases_succ,
    show (2:Fin 4)=Fin.succ (Fin.succ 0) by rfl,condZ]

set_option linter.unusedSimpArgs false in
theorem foldCons (base : PR 1) (step : PR 4) (p a t : M) :
    fold base step p (consN a t)=at4 step p a t (fold base step p t) := by
  rw [foldCourse]
  unfold course2M at4 foldBody
  simp only [chooseE,Equations.proj,push,Fin.cases_zero,consN,condS,fourE,headE,tailE,
    Fin.cases_succ,show (2:Fin 4)=Fin.succ (Fin.succ 0) by rfl,head,tail,predS,fstPair,sndPair,
    tableLookupM,show (1:Fin 4)=Fin.succ 0 by rfl]
  change at4 step p a t (slot (pairN a t⊖ₚt)
    (table2M (foldBody base step) (consN a t) p Z))=at4 step p a t (fold base step p t)
  have e := table2Entry (foldBody base step) t (consN a t) p Z (consGrows a t)
  rw [show slot (pairN a t⊖ₚt) (table2M (foldBody base step) (consN a t) p Z)=course2M (foldBody base step) t p Z from by simpa only [consN,predS] using e,←foldCourse]
#print axioms foldZero
#print axioms foldCons
end ModelSyntax
end ClassicalBuchholz.DecoratedWordNumeric
