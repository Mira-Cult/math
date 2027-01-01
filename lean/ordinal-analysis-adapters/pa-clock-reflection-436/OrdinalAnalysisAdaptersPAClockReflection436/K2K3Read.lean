import OrdinalAnalysisAdaptersPAClockReflection436.K2K3Core
import OrdinalAnalysisAdaptersPAClockReflection436.AcceptedLeafRead
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.Identity
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.Packed.Course Aperture.PRA.Packed.WordIndex
open PALogic.Spec.PA.Signed PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck PALogic.Spec.PA.Certificate.NumericalCheck.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Aperture.PRA.Model M]
attribute [local instance] Classical.propDecidable
attribute [local irreducible] checkedPR formHeightPR formValidPR

/-- Invert actual arbitrary-model K2 proof checker acceptance to its
three valid argument codes and exact original conclusion. -/
theorem acceptedK2Read (d f:M)(h:VProof d f)(tag:F (G d)=lit 3):
    ∃ p q r:M,VForm p∧VForm q∧VForm r∧G f=impN (impN (G p) (impN (G q) (G r))) (impN (impN (G p) (G q)) (impN (G p) (G r))) := by
  let w:=G (G d)
  let s:=at1 (tablePR PALogic.Spec.PA.Certificate.NumericalCheck.step) (pairN (lit 3) w)
  let a:=raw (fld 0:PR 2);let b:=raw (fld 1:PR 2);let c:=raw (fld 2:PR 2)
  obtain ⟨len,guards,row⟩:=acceptedLeafRead d f h 3 3 (by decide) tag [formOK (fld 0),formOK (fld 1),formOK (fld 2)]
    (imp (imp a (imp b c)) (imp (imp a b) (imp a c))) rfl
  obtain ⟨p,q,r,eq⟩:=wordLengthThree w len
  have hp:at1 formValidPR p≠Z:=by
    have e:=guards (formOK (fld 0)) (by simp)
    change eval (formOK (fld 0)) (vec (pairN (lit 3) w) s)≠Z at e
    rw [formOKModel,rawField,eq,wordGet] at e;exact e
  have hq:at1 formValidPR q≠Z:=by
    have e:=guards (formOK (fld 1)) (by simp)
    change eval (formOK (fld 1)) (vec (pairN (lit 3) w) s)≠Z at e
    rw [formOKModel,rawField,eq,wordGet] at e;exact e
  have hrr:at1 formValidPR r≠Z:=by
    have e:=guards (formOK (fld 2)) (by simp)
    change eval (formOK (fld 2)) (vec (pairN (lit 3) w) s)≠Z at e
    rw [formOKModel,rawField,eq,wordGet] at e;exact e
  have pv:=canonicalFormNonzero p hp
  have qv:=canonicalFormNonzero q hq
  have rv:=canonicalFormNonzero r hrr
  change at1 rows (pairN (lit 3) w)=pairN (F d) (G f) at row
  rw [eq] at row
  change at1 rows (parentCode 3 [p,q,r])=_ at row
  rw [k2Row p q r pv qv rv] at row
  have e:=congrArg G row;rw [sndPair,sndPair] at e
  exact ⟨p,q,r,pv,qv,rv,e.symm⟩

/-- Exact original K3 checker inversion. -/
theorem acceptedK3Read (d f:M)(h:VProof d f)(tag:F (G d)=lit 4):
    ∃ p q:M,VForm p∧VForm q∧G f=impN (impN (negN (G q)) (negN (G p))) (impN (G p) (G q)) := by
  let w:=G (G d)
  let s:=at1 (tablePR PALogic.Spec.PA.Certificate.NumericalCheck.step) (pairN (lit 4) w)
  let a:=raw (fld 0:PR 2);let b:=raw (fld 1:PR 2)
  obtain ⟨len,guards,row⟩:=acceptedLeafRead d f h 4 2 (by decide) tag [formOK (fld 0),formOK (fld 1)]
    (imp (imp (PALogic.Spec.PA.Certificate.NumericalCheck.neg b) (PALogic.Spec.PA.Certificate.NumericalCheck.neg a)) (imp a b)) rfl
  obtain ⟨p,q,eq⟩:=wordLengthTwo w len
  have hp:at1 formValidPR p≠Z:=by
    have e:=guards (formOK (fld 0)) (by simp)
    change eval (formOK (fld 0)) (vec (pairN (lit 4) w) s)≠Z at e
    rw [formOKModel,rawField,eq,wordGet] at e;exact e
  have hq:at1 formValidPR q≠Z:=by
    have e:=guards (formOK (fld 1)) (by simp)
    change eval (formOK (fld 1)) (vec (pairN (lit 4) w) s)≠Z at e
    rw [formOKModel,rawField,eq,wordGet] at e;exact e
  have pv:=canonicalFormNonzero p hp
  have qv:=canonicalFormNonzero q hq
  change at1 rows (pairN (lit 4) w)=pairN (F d) (G f) at row
  rw [eq] at row
  change at1 rows (parentCode 4 [p,q])=_ at row
  rw [k3Row p q pv qv] at row
  have e:=congrArg G row;rw [sndPair,sndPair] at e
  exact ⟨p,q,pv,qv,e.symm⟩
#print axioms acceptedK2Read
#print axioms acceptedK3Read
end PALogic.Spec.PA.Signed.Identity
