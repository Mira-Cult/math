import OrdinalAnalysisAdaptersPAClockReflection436.TermSubstitutionRead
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
attribute [local irreducible] checkedPR formHeightPR formValidPR termHeightPR termValidPR

theorem wordLengthOne (w:M)(h:at1 wordLengthPR w=lit 1):∃ a:M,w=word [a]:=by
  rcases splitWord w with z|⟨a,r,eq⟩
  · rw [z,lengthZero] at h;exact False.elim (Equations.nz _ h.symm)
  · rw [eq,lengthCons] at h
    have hz:at1 wordLengthPR r=Z:=Equations.inj _ _ h
    rcases splitWord r with rz|⟨b,u,er⟩
    · rw [eq,rz];exact ⟨a,rfl⟩
    · rw [er,lengthCons] at hz;exact False.elim (Equations.nz _ hz)

/-- Generic unary arithmetic source leaf inversion: the literal rule identity
and the previously proved original row equation fully determine the output. -/
theorem acceptedUnaryTermLeaf (d f:M)(h:VProof d f)(tag:Nat)(ht:tag<19)
    (htag:F (G d)=lit tag)(p:PR 2)(T:M→M)
    (hrule:rule tag=checked 1 [termOK (fld 0)] (constant 1) p)
    (hrow:∀ t:M,VTerm t→at1 rows (parentCode tag [t])=pairN O (T (G t))):
    ∃ t:M,VTerm t∧G f=T (G t):=by
  let w:=G (G d)
  let s:=at1 (tablePR PALogic.Spec.PA.Certificate.NumericalCheck.step) (pairN (lit tag) w)
  obtain ⟨len,guards,row⟩:=acceptedLeafRead d f h tag 1 ht htag [termOK (fld 0)] p hrule
  obtain ⟨t,eq⟩:=wordLengthOne w len
  have tv:VTerm t:=canonicalTermNonzero t (by
    have e:=guards (termOK (fld 0)) (by simp)
    change eval (termOK (fld 0)) (vec (pairN (lit tag) w) s)≠Z at e
    rw [termOKModel,rawField,eq,wordGet] at e;exact e)
  change at1 rows (pairN (lit tag) w)=pairN (F d) (G f) at row
  rw [eq] at row
  change at1 rows (parentCode tag [t])=_ at row
  rw [hrow t tv] at row
  have er:=congrArg G row;rw [sndPair,sndPair] at er
  exact ⟨t,tv,er.symm⟩

theorem acceptedBinaryTermLeaf (d f:M)(h:VProof d f)(tag:Nat)(ht:tag<19)
    (htag:F (G d)=lit tag)(p:PR 2)(T:M→M→M)
    (hrule:rule tag=checked 2 [termOK (fld 0),termOK (fld 1)] (constant 1) p)
    (hrow:∀ t u:M,VTerm t→VTerm u→at1 rows (parentCode tag [t,u])=pairN O (T (G t) (G u))):
    ∃ t u:M,VTerm t∧VTerm u∧G f=T (G t) (G u):=by
  let w:=G (G d)
  let s:=at1 (tablePR PALogic.Spec.PA.Certificate.NumericalCheck.step) (pairN (lit tag) w)
  obtain ⟨len,guards,row⟩:=acceptedLeafRead d f h tag 2 ht htag [termOK (fld 0),termOK (fld 1)] p hrule
  obtain ⟨t,u,eq⟩:=wordLengthTwo w len
  have tv:VTerm t:=canonicalTermNonzero t (by
    have e:=guards (termOK (fld 0)) (by simp)
    change eval (termOK (fld 0)) (vec (pairN (lit tag) w) s)≠Z at e
    rw [termOKModel,rawField,eq,wordGet] at e;exact e)
  have uv:VTerm u:=canonicalTermNonzero u (by
    have e:=guards (termOK (fld 1)) (by simp)
    change eval (termOK (fld 1)) (vec (pairN (lit tag) w) s)≠Z at e
    rw [termOKModel,rawField,eq,wordGet] at e;exact e)
  change at1 rows (pairN (lit tag) w)=pairN (F d) (G f) at row
  rw [eq] at row
  change at1 rows (parentCode tag [t,u])=_ at row
  rw [hrow t u tv uv] at row
  have er:=congrArg G row;rw [sndPair,sndPair] at er
  exact ⟨t,u,tv,uv,er.symm⟩

#print axioms acceptedUnaryTermLeaf
#print axioms acceptedBinaryTermLeaf
end PALogic.Spec.PA.Certificate.NumericalCheck.Model
