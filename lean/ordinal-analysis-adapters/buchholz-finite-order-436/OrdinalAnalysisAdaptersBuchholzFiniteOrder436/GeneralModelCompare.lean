import OrdinalAnalysisAdaptersBuchholzMathlib436.GeneralNumericDefs
import PRALogic.ModelAutomation.PackedCourse
set_option autoImplicit false
set_option linter.unusedSectionVars false -- shared parameterized model context
namespace ClassicalBuchholz.GeneralNumeric.ModelSyntax
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
/-- A literal pair of PR codes, interpreted in the given model. -/
class TagInput (M : Type) where
  cmp : PR 2
  valid : PR 1

variable {M : Type} [Ops M] [Model M] [TagInput M]
attribute [local instance] Classical.propDecidable

omit [Ops M] [Model M] [TagInput M] in
private theorem push0 {n : Nat} (x : M) (v : Fin n→M) : push x v 0=x := rfl
omit [Ops M] [Model M] [TagInput M] in
private theorem push1 {n : Nat} (x y : M) (v : Fin n→M) : push x (push y v) 1=y := rfl

def node (i a t : M) := S (pairN i (pairN a t))

theorem nodeNonzero (i a t : M) : node i a t≠Z := Equations.nz _

theorem nodeArg (i a t : M) : a<ₚnode i a t :=
  leSucc (leTrans (fstSmall _ _) (sndSmall _ _))
theorem nodeTail (i a t : M) : t<ₚnode i a t :=
  leSucc (leTrans (sndSmall _ _) (sndSmall _ _))

theorem rawCases (x : M) : x=Z ∨ ∃ i a t, x=node i a t := by
  by_cases h : x=Z
  · exact Or.inl h
  · right
    refine ⟨Packed.F (P x),Packed.F (Packed.G (P x)),Packed.G (Packed.G (P x)),?_⟩
    unfold node
    rw [decodePair,decodePair]
    exact (pos h).symm

theorem pairStrict {x y a b : M} (h : x<ₚa) (g : y<ₚb) : pairN x y<ₚpairN a b := by
  have he : S (x ⊕ₚ y) ≤ₚ a ⊕ₚ b := by
    rw [←addS]
    exact leTrans (leAddLeft x g) (leAddRight (leTrans (leStep _) h) b)
  have ht : tri (x ⊕ₚ y) ≤ₚ tri (a ⊕ₚ b) :=
    triMono (leTrans (leStep _) he)
  change S (tri (x ⊕ₚ y) ⊕ₚ y) ≤ₚ tri (a ⊕ₚ b) ⊕ₚ b
  rw [←addS]
  exact leTrans (leAddLeft _ g) (leAddRight ht _)

def tagBefore (i j : M) := at2 (TagInput.cmp (M:=M)) i j=O

def tagAdmitted (i : M) := at1 (TagInput.valid (M:=M)) i=O

theorem tagIfM {n : Nat} (a b u v : PR n) (xs : Fin n→M) :
    eval (tagIf (TagInput.cmp (M:=M)) a b u v) xs =
      if tagBefore (eval a xs) (eval b xs) then eval u xs else eval v xs := by
  unfold tagIf tagBefore
  rw [eqIfE',twoE,incE,Equations.zero]
  rfl

theorem tableLookupM {n : Nat} (i q w : PR n) (xs : Fin n→M) :
    eval (ParameterFreeReaders.Buchholz.tableLookup i q w) xs =
      slot (P (eval i xs) ⊖ₚ eval q xs) (eval w xs) := by
  unfold ParameterFreeReaders.Buchholz.tableLookup slot
  rw [headE,twoE,subE,oneE,predE,iterE]
  rfl

theorem tableEntryM (f : PR 2) (n q : M) (hq : q<ₚn) :
    slot (P n ⊖ₚ q) (at1 (ParameterFreeReaders.Buchholz.tablePR f) n) =
      at2 f q (at1 (ParameterFreeReaders.Buchholz.tablePR f) q) := by
  change slot (P n ⊖ₚ q) (FiniteTrace.PRCourse.tableM f n)=
    at2 f q (FiniteTrace.PRCourse.tableM f q)
  have hn : n≠Z := fun e=>noSuccZ _ (e ▸ hq)
  have e : P n ⊖ₚ q = n ⊖ₚ S q := by rw [←pos hn,subSS,predS]
  rw [e,FiniteTrace.PRCourse.tableSlotM f n _ (reflectLt hq),reflectTwice hq,
    FiniteTrace.PRCourse.courseEqM]

def compare (a b : M) := at2 (GeneralNumeric.comparePR (TagInput.cmp (M:=M))) a b

theorem compareBodyRec (a b : M) :
    compare a b =
      at2 (GeneralNumeric.compareBody (TagInput.cmp (M:=M))) (pairN a b) (at1 (ParameterFreeReaders.Buchholz.tablePR (GeneralNumeric.compareBody (TagInput.cmp (M:=M)))) (pairN a b)) := by
  unfold compare GeneralNumeric.comparePR at2
  simp only [twoE,oneE,pairE,Equations.proj,push0,push1]
  rfl

theorem compareZeroLeft (b : M) : compare Z b = if b=Z then Z else Aperture.PRA.O := by
  rw [compareBodyRec]
  unfold at2 GeneralNumeric.compareBody
  simp only [chooseE,oneE,fE,gE,Equations.proj,push0,fstPair,sndPair,condZ]
  by_cases h : b=Z
  · rw [h,condZ,Equations.zero]
    simp
  · rw [condNZ h,incE,Equations.zero]
    simp [h,Aperture.PRA.O]

theorem compareZeroRight (a : M) : compare a Z=Z := by
  by_cases h : a=Z
  · simp [h,compareZeroLeft]
  · rw [compareBodyRec]
    unfold at2 GeneralNumeric.compareBody
    simp only [chooseE,oneE,fE,gE,Equations.proj,push0,fstPair,sndPair,condZ]
    rw [condNZ h,Equations.zero]

theorem compareNode (i j a b t u : M) :
    compare (node i a t) (node j b u) =
      if tagBefore i j then Aperture.PRA.O else if i=j then
        if a=b then compare t u else compare a b else Z := by
  rw [compareBodyRec]
  unfold at2 GeneralNumeric.compareBody
  simp only [chooseE,oneE,fE,gE,Equations.proj,push0,fstPair,sndPair,node,condS]
  rw [tagIfM]
  simp only [oneE,fE,gE,Equations.proj,push0,predE,predS,fstPair,sndPair]
  by_cases h : tagBefore i j
  · rw [ite_eq_left h,ite_eq_left h,incE,Equations.zero]
    rfl
  · rw [ite_eq_right h,ite_eq_right h]
    by_cases e : i=j
    · subst j
      rw [ite_eq_left rfl,eqIfSame _ _ _ _ _ (by simp only [oneE,fE,gE,Equations.proj,push0,predE,predS,fstPair,sndPair])]
      by_cases e' : a=b
      · subst b
        rw [ite_eq_left rfl,eqIfSame _ _ _ _ _ (by simp only [oneE,fE,gE,Equations.proj,push0,predE,predS,fstPair,sndPair]),tableLookupM]
        simp only [oneE,fE,gE,Equations.proj,push0,push1,predE,predS,fstPair,sndPair,pairE]
        change slot (P (pairN (node i a t) (node i a u)) ⊖ₚ pairN t u)
          (at1 (ParameterFreeReaders.Buchholz.tablePR (GeneralNumeric.compareBody (TagInput.cmp (M:=M)))) (pairN (node i a t) (node i a u)))=compare t u
        rw [tableEntryM (GeneralNumeric.compareBody (TagInput.cmp (M:=M))) _ _ (pairStrict (nodeTail i a t) (nodeTail i a u))]
        exact (compareBodyRec t u).symm
      · rw [ite_eq_right e',eqIfDiff]
        · rw [tableLookupM]
          simp only [oneE,fE,gE,Equations.proj,push0,push1,predE,predS,fstPair,sndPair,pairE]
          change slot (P (pairN (node i a t) (node i b u)) ⊖ₚ pairN a b)
            (at1 (ParameterFreeReaders.Buchholz.tablePR (GeneralNumeric.compareBody (TagInput.cmp (M:=M)))) (pairN (node i a t) (node i b u)))=compare a b
          rw [tableEntryM (GeneralNumeric.compareBody (TagInput.cmp (M:=M))) _ _ (pairStrict (nodeArg i a t) (nodeArg i b u))]
          exact (compareBodyRec a b).symm
        · simpa only [oneE,fE,gE,Equations.proj,push0,predE,predS,fstPair,sndPair] using e'
    · rw [ite_eq_right e,eqIfDiff]
      · exact Equations.zero _
      · simpa only [oneE,fE,gE,Equations.proj,push0,predE,predS,fstPair,sndPair] using e

#print axioms compareNode
end ClassicalBuchholz.GeneralNumeric.ModelSyntax
