import OrdinalAnalysisAdaptersPAClockReflection436.ReceiptMesh
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
namespace Aperture.PRA.LiteralDiagonal.StepDown
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.Packed.Rows Aperture.PRA.LiteralDiagonal.Model
open BeeperPA.Ordinal.Coding BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Coded OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable

def meshHeadCheck :PR 2 :=
  let a:=PR.proj (0:Fin 2)
  let b:=PR.proj (1:Fin 2)
  chooseZero a (constant 1) (chooseZero b (constant 1)
    (eqIf (one validCode (two appendPR a b)) (constant 1)
      (eqIf (two rawLess (hd a) (hd b)) .zero (constant 1) .zero) (constant 1)))
theorem meshHeadExact (a b:M):at2 meshHeadCheck a b=O↔
    (a≠Z→b≠Z→validM (appendM a b)=O→lessM (head a) (head b)=Z) := by
  unfold meshHeadCheck at2
  simp only [chooseE,eqIfE',oneE,twoE,Equations.proj,headE,constE,Equations.zero]
  change cond a O (cond b O (if validM (appendM a b)=O then if lessM (head a) (head b)=Z then O else Z else O))=O↔_
  by_cases az:a=Z
  · rw [az,condZ];simp
  · rw [condNZ az]
    by_cases bz:b=Z
    · rw [bz,condZ];simp
    · rw [condNZ bz]
      by_cases v:validM (appendM a b)=O <;> by_cases h:lessM (head a) (head b)=Z <;>
        simp [az,bz,v,h,show (Z:M)≠O from fun q=>Equations.nz _ q.symm]

theorem meshHead (a b:M)(az:a≠Z)(bz:b≠Z)(h:validM (appendM a b)=O):
    lessM (head a) (head b)=Z := by
  apply (meshHeadExact a b).mp _ az bz h
  apply strongBool meshHeadCheck b
  intro a ih
  apply (meshHeadExact a b).mpr
  intro nz nb hb
  rcases splitWord a with z|⟨e,r,eq⟩
  · exact False.elim (nz z)
  · rw [eq,appendCons] at hb
    obtain ⟨_,vr,ho⟩:=validParts _ _ hb
    rw [eq,headCons]
    by_cases rz:r=Z
    · rw [rz,appendZero] at ho
      exact ho.resolve_left nb
    · have q := (meshHeadExact r b).mp (ih r (eq ▸ consGrows e r)) rz nb vr
      have p:=ho.resolve_left (appendNonzero _ _ rz)
      change lessM e (head (appendM r b))=Z at p
      rw [appendHead _ _ rz] at p
      exact weakLessTrans (head b) (head r) e q p

def meshPlusCheck :PR 2 :=
  let a:=PR.proj (0:Fin 2)
  let b:=PR.proj (1:Fin 2)
  eqIf (one validCode (two appendPR a b)) (constant 1)
    (eqIf (two plusPR a b) (two appendPR a b) (constant 1) .zero) (constant 1)
theorem meshPlusExact (a b:M):at2 meshPlusCheck a b=O↔
    (validM (appendM a b)=O→Aperture.PRA.LiteralDiagonal.Model.plusM a b=appendM a b) := by
  unfold meshPlusCheck at2
  simp only [eqIfE',oneE,twoE,Equations.proj,constE,Equations.zero]
  change (if validM (appendM a b)=O then if Aperture.PRA.LiteralDiagonal.Model.plusM a b=appendM a b then O else Z else O)=O↔_
  by_cases v:validM (appendM a b)=O <;> by_cases e:Aperture.PRA.LiteralDiagonal.Model.plusM a b=appendM a b <;> simp [v,e,show (Z:M)≠O from fun q=>Equations.nz _ q.symm]

theorem plusOnMesh (a b:M)(h:validM (appendM a b)=O):
    Aperture.PRA.LiteralDiagonal.Model.plusM a b=appendM a b := by
  apply (meshPlusExact a b).mp _ h
  apply strongBool meshPlusCheck b
  intro a ih
  apply (meshPlusExact a b).mpr
  intro v
  by_cases bz:b=Z
  · rw [bz,plusZeroRight,appendRightZero]
  · rcases splitWord a with z|⟨e,r,eq⟩
    · rw [z,plusZeroLeft,appendZero]
    · have hb:=meshHead a b (by rw [eq];exact Equations.nz _) bz v
      rw [eq,headCons] at hb
      rw [eq,appendCons] at v
      rw [eq,plusCons e r b bz,ite_eq_left hb,appendCons]
      rw [(meshPlusExact r b).mp (ih r (eq ▸ consGrows e r)) (validParts _ _ v).2.1]

/-- The exact R ordinal assignment (ordinary sum) agrees with the
meshed concatenation. The prefix receipt ends at this child's
ordinary sum plus a single successor, rather than merely below it. -/
theorem rOrdinaryReceipt (s p top child k:M)
    (h:ReceiptInfo s top (appendM child (consN Z Z)) k)
    (mesh:validM (appendM p top)=O)(vc:validM child=O):
    ReceiptInfo (at2 prefixReceiptPR p s) (Aperture.PRA.LiteralDiagonal.Model.plusM p top)
      (appendM (Aperture.PRA.LiteralDiagonal.Model.plusM p child) (consN Z Z)) k := by
  have h' := rPrefixReceipt s p top child k h mesh
  rw [plusOnMesh _ _ mesh]
  have le:weakM child top:=by
    have w:=stepOrder s h.1
    rw [h.2.1,h.2.2.1] at w
    have inc:=PALogic.Spec.PA.Signed.Preproof.ordinalIncrementStrict child
    rcases w with e|lt
    · exact .inr (e ▸ inc)
    · exact .inr (lessTrans _ _ _ inc lt)
  have mc:=meshDown p top child mesh vc le
  rw [plusOnMesh _ _ mc,appendAssoc]
  exact h'
#print axioms meshHead
#print axioms plusOnMesh
#print axioms rOrdinaryReceipt
end Aperture.PRA.LiteralDiagonal.StepDown
