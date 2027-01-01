import OrdinalAnalysisAdaptersPAClockReflection436.LogicalCutDegree
import OrdinalAnalysisAdaptersPAClockReflection436.SequentResourceBound
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.Preproof
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.Packed.Rows
open Aperture.PRA.LiteralDiagonal.Model
open BeeperPA.Ordinal.Coding.Model PALogic.Spec.PA.Signed
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable

theorem maxAssoc (a b c:M):normMax a (normMax b c)=normMax (normMax a b) c := by
  have L:= (normMaxLe a (normMax b c) (normMax (normMax a b) c)).mpr
    ⟨leTrans ((normMaxLe _ _ _).mp (leR _)).1 ((normMaxLe _ _ _).mp (leR _)).1,
     (normMaxLe _ _ _).mpr
      ⟨leTrans ((normMaxLe _ _ _).mp (leR _)).2 ((normMaxLe _ _ _).mp (leR _)).1,
        ((normMaxLe _ _ _).mp (leR _)).2⟩⟩
  have R: normMax (normMax a b) c≤ₚnormMax a (normMax b c) :=
    (normMaxLe _ _ _).mpr
      ⟨(normMaxLe _ _ _).mpr
        ⟨((normMaxLe _ _ _).mp (leR _)).1,leTrans ((normMaxLe _ _ _).mp (leR _)).1 ((normMaxLe _ _ _).mp (leR _)).2⟩,
        leTrans ((normMaxLe _ _ _).mp (leR _)).2 ((normMaxLe _ _ _).mp (leR _)).2⟩
  rcases ltOrEq L with lt|eq
  · exact False.elim (notLT _ (leTrans lt R))
  · exact eq

def resourcePositiveCheck :PR 1:=ltIf (one resourceBoundPR (.proj 0)) (constant 1) .zero (constant 1)
theorem resourcePositiveExact (w:M):at1 resourcePositiveCheck w=O↔O≤ₚresourceBound w := by
  unfold resourcePositiveCheck at1
  by_cases h:resourceBound w<ₚO
  · have h':eval (one resourceBoundPR (.proj 0)) (push w Fin.elim0)<ₚeval (constant 1) (push w Fin.elim0):=by
      rw [oneE,Equations.proj,constE];exact h
    rw [ltIfYes _ _ _ _ _ h',Equations.zero]
    exact ⟨fun q=>False.elim (Equations.nz _ q.symm),fun q=>False.elim (notLT _ (leTrans h q))⟩
  · have le:O≤ₚresourceBound w:=(leOrLt _ _).resolve_right h
    have h':eval (constant 1) (push w Fin.elim0)≤ₚeval (one resourceBoundPR (.proj 0)) (push w Fin.elim0):=by
      rw [oneE,Equations.proj,constE];exact le
    rw [ltIfNo _ _ _ _ _ h',constE]
    exact ⟨fun _=>le,fun _=>rfl⟩
theorem resourcePositive (w:M):O≤ₚresourceBound w := by
  apply (resourcePositiveExact w).mp
  apply strongBool1
  intro w ih
  apply (resourcePositiveExact w).mpr
  rcases splitWord w with z|⟨a,r,eq⟩
  · rw [z,resourceZero];exact leR _
  · have r':= (resourcePositiveExact r).mp (ih r (eq ▸ consGrows a r))
    rw [eq,resourceCons]
    by_cases h:F a=lit 3
    · rw [ite_eq_left h];exact leTrans r' ((normMaxLe _ _ _).mp (leR _)).2
    · rw [ite_eq_right h];exact r'
def resourceAppendCheck :PR 2 :=
  eqIf (one resourceBoundPR (two appendPR (.proj 0) (.proj 1)))
    (normMaxPR (one resourceBoundPR (.proj 0)) (one resourceBoundPR (.proj 1))) (constant 1) .zero
theorem resourceAppendExact (l r:M):at2 resourceAppendCheck l r=O↔
    resourceBound (appendM l r)=normMax (resourceBound l) (resourceBound r) := by
  unfold resourceAppendCheck at2
  simp only [eqIfE',oneE,twoE,Equations.proj,normMaxExact,constE,Equations.zero]
  change (if resourceBound (appendM l r)=normMax (resourceBound l) (resourceBound r) then O else Z)=O↔_
  split <;> simp_all [show (Z:M)≠O from fun e=>Equations.nz _ e.symm]
theorem resourceAppend (l r:M):resourceBound (appendM l r)=normMax (resourceBound l) (resourceBound r) := by
  apply (resourceAppendExact l r).mp
  apply strongBool resourceAppendCheck r
  intro l ih
  apply (resourceAppendExact l r).mpr
  rcases splitWord l with z|⟨a,t,eq⟩
  · rw [z,appendZero,resourceZero,maxRight _ _ (resourcePositive r)]
  · have recH:=(resourceAppendExact t r).mp (ih t (eq ▸ consGrows a t))
    rw [eq,appendCons,resourceCons,resourceCons,recH]
    by_cases h:F a=lit 3
    · rw [ite_eq_left h,ite_eq_left h,maxAssoc]
    · rw [ite_eq_right h,ite_eq_right h]

def resourceDeleteCheck :PR 2 :=
  eqIf (one resourceBoundPR (two deletePR (.proj 0) (.proj 1))) (one resourceBoundPR (.proj 0)) (constant 1) .zero
theorem resourceDeleteExact (w a:M):at2 resourceDeleteCheck w a=O↔resourceBound (deleteM a w)=resourceBound w := by
  unfold resourceDeleteCheck at2
  simp only [eqIfE',oneE,twoE,Equations.proj,constE,Equations.zero]
  change (if resourceBound (deleteM a w)=resourceBound w then O else Z)=O↔_
  split <;> simp_all [show (Z:M)≠O from fun e=>Equations.nz _ e.symm]
theorem resourceDelete (w a:M)(h:F a≠lit 3):resourceBound (deleteM a w)=resourceBound w := by
  apply (resourceDeleteExact w a).mp
  apply strongBool resourceDeleteCheck a
  intro w ih
  apply (resourceDeleteExact w a).mpr
  rcases splitWord w with z|⟨b,r,eq⟩
  · rw [z,deleteZero]
  · have recH:=(resourceDeleteExact r a).mp (ih r (eq ▸ consGrows b r))
    rw [eq,deleteCons,resourceCons]
    by_cases e:b=a
    · rw [ite_eq_left e,e,ite_eq_right h,recH]
    · rw [ite_eq_right e,resourceCons,recH]

/-- Literal negative-resource maximum preserved when reducing an
ordinary arithmetic formula, not a resource literal. -/
theorem resourceCut (A l r:M)(h:F A≠lit 3)(h':F (flipM A)≠lit 3):
    resourceBound (sequentCut A l r)=normMax (resourceBound l) (resourceBound r) := by
  rw [sequentCut,resourceAppend,resourceDelete _ _ h',resourceDelete _ _ h]
#print axioms resourcePositive
#print axioms resourceAppend
#print axioms resourceDelete
#print axioms resourceCut
end PALogic.Spec.PA.Signed.Preproof
