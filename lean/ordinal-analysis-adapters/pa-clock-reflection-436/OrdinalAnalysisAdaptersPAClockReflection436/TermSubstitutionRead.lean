import OrdinalAnalysisAdaptersPAClockReflection436.AcceptedLeafRead
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Certificate.NumericalCheck.Model
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.Packed.Course Aperture.PRA.Packed.WordIndex
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Aperture.PRA.Model M]
attribute [local instance] Classical.propDecidable
attribute [local irreducible] checkedPR formHeightPR formValidPR termHeightPR termValidPR

theorem canonicalTermNonzero (t:M)(h:at1 termValidPR t≠Z):VTerm t:=by
  have e:at1 termValidPR t=Z∨at1 termValidPR t=O:=by
    rw [termValidPR]
    unfold at1
    simp only [chooseE,oneE,Equations.proj,fE,gE,eqIfE',constE,Equations.zero]
    change cond (at1 termHeightPR (G t)) Z (if F t=at1 termHeightPR (G t) then O else Z)=Z∨cond (at1 termHeightPR (G t)) Z (if F t=at1 termHeightPR (G t) then O else Z)=O
    by_cases H:at1 termHeightPR (G t)=Z
    · rw [H,condZ];exact .inl rfl
    · rw [condNZ H];split <;> first | exact .inl rfl | exact .inr rfl
  exact e.resolve_left h

/-- Exact original accepted universal-elimination proof rule, including
its actual capture-safe original numerical guard. -/
theorem acceptedAllElimRead (d f:M)(h:VProof d f)(htag:F (G d)=lit 7):
    ∃ x t p:M,G (G d)=word [x,t,p]∧VTerm t∧VForm p∧at2 safePR (G p) (pairN x (G t))≠Z∧
      G f=impN (allN x (G p)) (substN (G p) x (G t)):=by
  let w:=G (G d)
  let s:=at1 (tablePR PALogic.Spec.PA.Certificate.NumericalCheck.step) (pairN (lit 7) w)
  let a:=fld 0;let b:=raw (fld 1);let c:=raw (fld 2)
  obtain ⟨len,guards,row⟩:=acceptedLeafRead d f h 7 3 (by decide) htag [termOK (fld 1),formOK (fld 2),safe c a b] (imp (all a c) (subst c a b)) rfl
  obtain ⟨x,t,p,eq⟩:=wordLengthThree w len
  have ht:at1 termValidPR t≠Z:=by
    have e:=guards (termOK (fld 1)) (by simp)
    change eval (termOK (fld 1)) (vec (pairN (lit 7) w) s)≠Z at e
    rw [termOKModel,rawField,eq,wordGet] at e;exact e
  have hp:at1 formValidPR p≠Z:=by
    have e:=guards (formOK (fld 2)) (by simp)
    change eval (formOK (fld 2)) (vec (pairN (lit 7) w) s)≠Z at e
    rw [formOKModel,rawField,eq,wordGet] at e;exact e
  have hs:at2 safePR (G p) (pairN x (G t))≠Z:=by
    have e:=guards (safe c a b) (by simp)
    change eval (safe c a b) (vec (pairN (lit 7) w) s)≠Z at e
    unfold safe a b c at e
    rw [twoE,pairE,rawModel,rawField,rawModel,rawField,rawField,eq,wordGet,wordGet,wordGet] at e
    exact e
  have tv:=canonicalTermNonzero t ht
  have pv:=canonicalFormNonzero p hp
  change at1 rows (pairN (lit 7) w)=pairN (F d) (G f) at row
  rw [eq] at row
  change at1 rows (parentCode 7 [x,t,p])=_ at row
  rw [allElimRow x t p tv pv hs] at row
  have er:=congrArg G row;rw [sndPair,sndPair] at er
  exact ⟨x,t,p,eq,tv,pv,hs,er.symm⟩

/-- Actual accepted equality substitution source rule with both
original checked capture guards, independent of any grounding. -/
theorem acceptedEqSubstRead (d f:M)(h:VProof d f)(htag:F (G d)=lit 9):
    ∃ x t u p:M,G (G d)=word [x,t,u,p]∧VTerm t∧VTerm u∧VForm p∧at2 safePR (G p) (pairN x (G t))≠Z∧at2 safePR (G p) (pairN x (G u))≠Z∧
      G f=impN (eqN (G t) (G u)) (impN (substN (G p) x (G t)) (substN (G p) x (G u))):=by
  let w:=G (G d)
  let s:=at1 (tablePR PALogic.Spec.PA.Certificate.NumericalCheck.step) (pairN (lit 9) w)
  let a:=fld 0;let b:=raw (fld 1);let c:=raw (fld 2);let z:=raw (fld 3)
  obtain ⟨len,guards,row⟩:=acceptedLeafRead d f h 9 4 (by decide) htag [termOK (fld 1),termOK (fld 2),formOK (fld 3),safe z a b,safe z a c]
    (imp (eq b c) (imp (subst z a b) (subst z a c))) rfl
  obtain ⟨x,t,u,p,eq⟩:=wordLengthFour w len
  have ht:at1 termValidPR t≠Z:=by
    have e:=guards (termOK (fld 1)) (by simp)
    change eval (termOK (fld 1)) (vec (pairN (lit 9) w) s)≠Z at e
    rw [termOKModel,rawField,eq,wordGet] at e;exact e
  have hu:at1 termValidPR u≠Z:=by
    have e:=guards (termOK (fld 2)) (by simp)
    change eval (termOK (fld 2)) (vec (pairN (lit 9) w) s)≠Z at e
    rw [termOKModel,rawField,eq,wordGet] at e;exact e
  have hp:at1 formValidPR p≠Z:=by
    have e:=guards (formOK (fld 3)) (by simp)
    change eval (formOK (fld 3)) (vec (pairN (lit 9) w) s)≠Z at e
    rw [formOKModel,rawField,eq,wordGet] at e;exact e
  have hs:at2 safePR (G p) (pairN x (G t))≠Z:=by
    have e:=guards (safe z a b) (by simp)
    change eval (safe z a b) (vec (pairN (lit 9) w) s)≠Z at e
    unfold safe a b z at e;rw [twoE,pairE,rawModel,rawField,rawModel,rawField,rawField,eq,wordGet,wordGet,wordGet] at e;exact e
  have hs':at2 safePR (G p) (pairN x (G u))≠Z:=by
    have e:=guards (safe z a c) (by simp)
    change eval (safe z a c) (vec (pairN (lit 9) w) s)≠Z at e
    unfold safe a c z at e;rw [twoE,pairE,rawModel,rawField,rawModel,rawField,rawField,eq,wordGet,wordGet,wordGet] at e;exact e
  have tv:=canonicalTermNonzero t ht
  have uv:=canonicalTermNonzero u hu
  have pv:=canonicalFormNonzero p hp
  change at1 rows (pairN (lit 9) w)=pairN (F d) (G f) at row
  rw [eq] at row
  change at1 rows (parentCode 9 [x,t,u,p])=_ at row
  rw [eqSubstRow x t u p tv uv pv hs hs'] at row
  have er:=congrArg G row;rw [sndPair,sndPair] at er
  exact ⟨x,t,u,p,eq,tv,uv,pv,hs,hs',er.symm⟩
#print axioms acceptedAllElimRead
#print axioms acceptedEqSubstRead
end PALogic.Spec.PA.Certificate.NumericalCheck.Model
