import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.GeneralModelCompare
set_option autoImplicit false
set_option linter.unusedSectionVars false -- shared parameterized model context
namespace ClassicalBuchholz.GeneralNumeric.ModelSyntax
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
variable {M : Type} [Ops M] [Model M] [TagInput M]

def flattenBody : PR 2 :=
  let n : PR 2 := .proj 0
  let w : PR 2 := .proj 1
  let i := one first (one pred n)
  let a := one first (one second (one pred n))
  let t := one second (one second (one pred n))
  chooseZero n .zero (inc (pair (pair i a) (ParameterFreeReaders.Buchholz.tableLookup n t w)))

def flattenPR : PR 1 := FiniteTrace.PRCourse.course flattenBody

def unflattenBody : PR 2 :=
  let n : PR 2 := .proj 0
  let w : PR 2 := .proj 1
  let p := one first (one pred n)
  let t := one second (one pred n)
  let i := one first p
  let a := one second p
  chooseZero n .zero (inc (pair i (pair a (ParameterFreeReaders.Buchholz.tableLookup n t w))))

def unflattenPR : PR 1 := FiniteTrace.PRCourse.course unflattenBody
def flatten (t : M) := at1 flattenPR t
def unflatten (w : M) := at1 unflattenPR w

omit [Ops M] [Model M] [TagInput M] in
private theorem push0 {n : Nat} (x : M) (v : Fin n→M) : push x v 0=x := rfl
omit [Ops M] [Model M] [TagInput M] in
private theorem push1 {n : Nat} (x y : M) (v : Fin n→M) : push x (push y v) 1=y := rfl

theorem flattenZero : flatten (Z:M)=Z := by
  change FiniteTrace.PRCourse.courseM flattenBody Z=Z
  rw [FiniteTrace.PRCourse.courseEqM]
  unfold at2 flattenBody
  simp only [chooseE,Equations.proj,push0,condZ,Equations.zero]

theorem unflattenZero : unflatten (Z:M)=Z := by
  change FiniteTrace.PRCourse.courseM unflattenBody Z=Z
  rw [FiniteTrace.PRCourse.courseEqM]
  unfold at2 unflattenBody
  simp only [chooseE,Equations.proj,push0,condZ,Equations.zero]

theorem flattenNode (i a t : M) :
    flatten (node i a t)=consN (pairN i a) (flatten t) := by
  change FiniteTrace.PRCourse.courseM flattenBody (node i a t)=_
  rw [FiniteTrace.PRCourse.courseEqM]
  unfold at2 flattenBody
  simp only [chooseE,Equations.proj,push0,node,condS,incE,pairE,oneE,fE,gE,predE,predS,fstPair,sndPair,tableLookupM,push1]
  have h := tableEntryM flattenBody (node i a t) t (nodeTail i a t)
  have h' : slot (pairN i (pairN a t)⊖ₚt)
      (FiniteTrace.PRCourse.tableM flattenBody (node i a t))=flatten t := by
    rw [show flatten t=FiniteTrace.PRCourse.courseM flattenBody t from rfl,FiniteTrace.PRCourse.courseEqM]
    change slot (P (node i a t)⊖ₚt) (FiniteTrace.PRCourse.tableM flattenBody (node i a t))=at2 flattenBody t (FiniteTrace.PRCourse.tableM flattenBody t) at h
    simpa only [node,predS] using h
  change S (pairN (pairN i a) (slot (pairN i (pairN a t)⊖ₚt) (FiniteTrace.PRCourse.tableM flattenBody (node i a t))))=consN (pairN i a) (flatten t)
  rw [h']
  rfl

theorem unflattenCons (p t : M) : unflatten (consN p t)=node (Packed.F p) (Packed.G p) (unflatten t) := by
  change FiniteTrace.PRCourse.courseM unflattenBody (consN p t)=_
  rw [FiniteTrace.PRCourse.courseEqM]
  unfold at2 unflattenBody
  simp only [chooseE,Equations.proj,push0,consN,condS,incE,pairE,oneE,fE,gE,predE,predS,fstPair,sndPair,tableLookupM,push1]
  have lt : t<ₚconsN p t := leSucc (sndSmall _ _)
  have h := tableEntryM unflattenBody (consN p t) t lt
  have h' : slot (pairN p t⊖ₚt)
      (FiniteTrace.PRCourse.tableM unflattenBody (consN p t))=unflatten t := by
    rw [show unflatten t=FiniteTrace.PRCourse.courseM unflattenBody t from rfl,FiniteTrace.PRCourse.courseEqM]
    change slot (P (consN p t)⊖ₚt) (FiniteTrace.PRCourse.tableM unflattenBody (consN p t))=at2 unflattenBody t (FiniteTrace.PRCourse.tableM unflattenBody t) at h
    simpa only [consN,predS] using h
  change S (pairN (Packed.F p) (pairN (Packed.G p) (slot (pairN p t⊖ₚt) (FiniteTrace.PRCourse.tableM unflattenBody (consN p t)))))=node (Packed.F p) (Packed.G p) (unflatten t)
  rw [h']
  rfl

#print axioms flattenNode
#print axioms unflattenCons
end ClassicalBuchholz.GeneralNumeric.ModelSyntax
