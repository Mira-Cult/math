import PRAL2BridgeMathlib436.LiteralFormulaSubstitutionModel

/-! The actual raw-formula substitution outputs preserve validity,
proved internally by PR strong induction in every model. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.CodedOmega.Literal.ModelArithmetic
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
open Aperture.PRA.Packed.Parametric
variable {M : Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

def subValidityCheck (num : Bool) : PR 2 :=
  chooseZero (one formHeightLiteral (.proj 0)) (constant 1)
    (nonzeroPR (one formHeightLiteral (two (subPR num) (.proj 1) (.proj 0))))

theorem subValidityCheckIff (num : Bool) (n x t : M) :
    at2 (subValidityCheck num) n (pairN x t)=O ↔
      (formHeightM n≠Z→formHeightM (subFormM num x t n)≠Z) := by
  unfold at2 subValidityCheck
  simp only [chooseE,oneE,Equations.proj,constE,nonzeroPRModel,twoE,condModel]
  change (if formHeightM n=Z then O else if formHeightM (subFormM num x t n)=Z then Z else O)=O ↔ _
  by_cases hn:formHeightM n=Z <;> by_cases hs:formHeightM (subFormM num x t n)=Z <;> simp [hn,hs,O];exact fun h=>Equations.nz Z h.symm

theorem subFormulaValid (num : Bool) (n x t : M) (vn:formHeightM n≠Z)
    (vt:num=true→termHeightM t≠Z) : formHeightM (subFormM num x t n)≠Z := by
  apply (subValidityCheckIff num n x t).mp ?_ vn
  apply strongBool (subValidityCheck num) (pairN x t)
  intro m ih
  apply (subValidityCheckIff num m x t).mpr
  intro hv
  have sub (q : M) (lt:q<ₚm) (hq:formHeightM q≠Z) :=
    (subValidityCheckIff num q x t).mp (ih q lt) hq
  rcases formulaCase m hv with ⟨tag,p,q,ht,rfl,vp,vq⟩|⟨p,X,rfl,vp⟩|⟨p,q,rfl,vp,vq⟩|⟨p,rfl,vp⟩|⟨tag,X,p,ht,rfl,vp⟩
  · rw [subFormAtomic num tag ht]
    cases num
    · exact (formAtomicValid tag ht _ _).mpr ⟨vp,vq⟩
    · exact (formAtomicValid tag ht _ _).mpr ⟨(termSubSound p x t Z vp (vt rfl)).1,(termSubSound q x t Z vq (vt rfl)).1⟩
  · rw [subFormMem]
    cases num
    · exact (formMemValid _ _).mpr vp
    · exact (formMemValid _ _).mpr (termSubSound p x t Z vp (vt rfl)).1
  · rw [subFormImp,formImpValid]
    exact ⟨sub p (codeTwoLeftSmall 3 (by decide) _ _) vp,sub q (codeTwoRightSmall 3 (by decide) _ _) vq⟩
  · rw [subFormNeg,formNegValid]
    exact sub p (codeOneSmall 4 (by decide) _) vp
  · rw [subFormAll num tag ht,formAllValid tag ht]
    split
    · exact vp
    · exact sub p (codeTwoRightSmall tag (by omega) _ _) vp

#print axioms subFormulaValid
end L2Logic.CodedOmega.Literal.ModelArithmetic
