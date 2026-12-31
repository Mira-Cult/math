import PRAL2BridgeMathlib436.LiteralSubstitutionAssignment
import PRAL2BridgeMathlib436.LiteralFormulaScopeQuantifier

/-! Exact numerical local substitution laws used for the literal
satisfaction proof at the three atomic tags. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.CodedOmega.Literal.ModelArithmetic
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
open Aperture.PRA.Packed.Parametric L2Logic.Arithmetized
variable {M : Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

def subTermIf (num : Bool) (x t p : M) := if num then subTermM x t p else p
noncomputable def subSetIf (num : Bool) (x t X : M) := if num then X else if X=x then t else X

theorem subTermIfSound (num : Bool) (x t p a : M) (valid:termHeightM p≠Z)
    (vt:num=true→termHeightM t≠Z) :
    termHeightM (subTermIf num x t p)≠Z ∧ termEvalM a (subTermIf num x t p)=termEvalM (subUpdateA num x t a) p := by
  cases num
  · exact ⟨valid,rfl⟩
  · exact termSubSound p x t a valid (vt rfl)

theorem subSetIfSound (num : Bool) (x t X b : M) :
    lookupM b (subSetIf num x t X)=lookupM (subUpdateB num x t b) X := by
  cases num
  · unfold subSetIf subUpdateB
    simp only [Bool.false_eq_true,ite_false]
    rw [lookupUpdate]
    by_cases h:X=x
    · rw [ite_eq_left h,ite_eq_left h.symm]
    · rw [ite_eq_right h,ite_eq_right (Ne.symm h)]
  · rfl

theorem subAtomModel (num : Bool) (tag : Nat) (ht:tag=0∨tag=1) (p x t a : M)
    (h:subSafeInputs num p x t) (te:F p=lit tag) :
    let l:=F (G p);let r:=G (G p)
    subFormM num x t p=codeTwoM tag (subTermIf num x t l) (subTermIf num x t r) ∧
      termHeightM l≠Z ∧ termHeightM r≠Z ∧
      termHeightM (subTermIf num x t l)≠Z ∧ termHeightM (subTermIf num x t r)≠Z ∧
      termEvalM a (subTermIf num x t l)=termEvalM (subUpdateA num x t a) l ∧
      termEvalM a (subTermIf num x t r)=termEvalM (subUpdateA num x t a) r := by
  let l:=F (G p);let r:=G (G p)
  have e:p=codeTwoM tag l r:=by unfold codeTwoM l r;rw [decodePair,←te,decodePair]
  have code : subFormM num x t p=codeTwoM tag (subTermIf num x t l) (subTermIf num x t r):=by
    conv_lhs=>rw [e]
    rw [subFormAtomic num tag ht]
    cases num <;> rfl
  obtain ⟨vl,vr⟩:=(formAtomicValid tag ht l r).mp (e ▸ h.1)
  obtain ⟨sl,el⟩:=subTermIfSound num x t l a vl h.2.1
  obtain ⟨sr,er⟩:=subTermIfSound num x t r a vr h.2.1
  exact ⟨code,vl,vr,sl,sr,el,er⟩

theorem subMemModel (num : Bool) (p x t a b : M) (h:subSafeInputs num p x t) (te:F p=lit 2) :
    let l:=F (G p);let r:=G (G p)
    subFormM num x t p=codeTwoM 2 (subTermIf num x t l) (subSetIf num x t r) ∧
      termHeightM l≠Z ∧ termHeightM (subTermIf num x t l)≠Z ∧
      termEvalM a (subTermIf num x t l)=termEvalM (subUpdateA num x t a) l ∧
      lookupM b (subSetIf num x t r)=lookupM (subUpdateB num x t b) r := by
  let l:=F (G p);let r:=G (G p)
  have e:p=codeTwoM 2 l r:=by unfold codeTwoM l r;rw [decodePair,←te,decodePair]
  have code : subFormM num x t p=codeTwoM 2 (subTermIf num x t l) (subSetIf num x t r):=by
    conv_lhs=>rw [e]
    rw [subFormMem]
    cases num <;> rfl
  have vl:termHeightM l≠Z:=(formMemValid _ _).mp (e ▸ h.1)
  obtain ⟨sl,el⟩:=subTermIfSound num x t l a vl h.2.1
  exact ⟨code,vl,sl,el,subSetIfSound num x t r b⟩

#print axioms subAtomModel
#print axioms subMemModel
end L2Logic.CodedOmega.Literal.ModelArithmetic
