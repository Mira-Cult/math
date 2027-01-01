import OrdinalAnalysisAdaptersPAClockReflection436.AcceptedLeafRead
import OrdinalAnalysisAdaptersPAClockReflection436.QuantifierPrefixRules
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

/-- Invert arbitrary accepted original all-distribution source rule. -/
theorem acceptedAllDistRead (d f:M)(h:VProof d f)(htag:F (G d)=lit 5):
    ∃ x p q:M,VForm p∧VForm q∧G f=impN (allN x (impN (G p) (G q))) (impN (allN x (G p)) (allN x (G q))) := by
  let w:=G (G d)
  let s:=at1 (tablePR PALogic.Spec.PA.Certificate.NumericalCheck.step) (pairN (lit 5) w)
  let a:=fld 0;let b:=raw (fld 1);let c:=raw (fld 2)
  obtain ⟨len,guards,row⟩:=acceptedLeafRead d f h 5 3 (by decide) htag [formOK (fld 1),formOK (fld 2)]
    (imp (all a (imp b c)) (imp (all a b) (all a c))) rfl
  obtain ⟨x,p,q,eq⟩:=wordLengthThree w len
  have hp:at1 formValidPR p≠Z:=by
    have e:=guards (formOK (fld 1)) (by simp)
    change eval (formOK (fld 1)) (vec (pairN (lit 5) w) s)≠Z at e
    rw [formOKModel,rawField,eq,wordGet] at e;exact e
  have hq:at1 formValidPR q≠Z:=by
    have e:=guards (formOK (fld 2)) (by simp)
    change eval (formOK (fld 2)) (vec (pairN (lit 5) w) s)≠Z at e
    rw [formOKModel,rawField,eq,wordGet] at e;exact e
  have pv:=canonicalFormNonzero p hp
  have qv:=canonicalFormNonzero q hq
  change at1 rows (pairN (lit 5) w)=pairN (F d) (G f) at row
  rw [eq] at row
  change at1 rows (parentCode 5 [x,p,q])=_ at row
  rw [allDistRow x p q pv qv] at row
  have e:=congrArg G row;rw [sndPair,sndPair] at e
  exact ⟨x,p,q,pv,qv,e.symm⟩

/-- Invert actual accepted vacuous universal rule, obtaining the actual
original free-variable checker guard. -/
theorem acceptedAllVacuousRead (d f:M)(h:VProof d f)(htag:F (G d)=lit 6):
    ∃ x p:M,VForm p∧at2 freePR (G p) x=Z∧G f=impN (G p) (allN x (G p)) := by
  let w:=G (G d)
  let s:=at1 (tablePR PALogic.Spec.PA.Certificate.NumericalCheck.step) (pairN (lit 6) w)
  let a:=fld 0;let b:=raw (fld 1)
  obtain ⟨len,guards,row⟩:=acceptedLeafRead d f h 6 2 (by decide) htag [formOK (fld 1),fresh b a]
    (imp b (all a b)) rfl
  obtain ⟨x,p,eq⟩:=wordLengthTwo w len
  have hp:at1 formValidPR p≠Z:=by
    have e:=guards (formOK (fld 1)) (by simp)
    change eval (formOK (fld 1)) (vec (pairN (lit 6) w) s)≠Z at e
    rw [formOKModel,rawField,eq,wordGet] at e;exact e
  have freshp:at2 freePR (G p) x=Z:=by
    have e:=guards (fresh b a) (by simp)
    change eval (fresh b a) (vec (pairN (lit 6) w) s)≠Z at e
    unfold fresh negBit b a at e
    rw [chooseE,twoE,rawModel,rawField,rawField,eq,wordGet,wordGet] at e
    change cond (at2 freePR (G p) x) (eval (constant 1) (vec (pairN (lit 6) (word [x,p])) s)) (eval PR.zero (vec (pairN (lit 6) (word [x,p])) s))≠Z at e
    by_contra hn
    rw [condNZ hn,Equations.zero] at e;exact e rfl
  have pv:=canonicalFormNonzero p hp
  change at1 rows (pairN (lit 6) w)=pairN (F d) (G f) at row
  rw [eq] at row
  change at1 rows (parentCode 6 [x,p])=_ at row
  rw [allVacuousRow x p pv freshp] at row
  have er:=congrArg G row;rw [sndPair,sndPair] at er
  exact ⟨x,p,pv,freshp,er.symm⟩

#print axioms acceptedAllDistRead
#print axioms acceptedAllVacuousRead
end PALogic.Spec.PA.Signed.Identity
