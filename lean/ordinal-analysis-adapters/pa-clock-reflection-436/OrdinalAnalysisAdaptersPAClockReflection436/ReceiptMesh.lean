import OrdinalAnalysisAdaptersPAClockReflection436.ReceiptExponent
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
namespace Aperture.PRA.LiteralDiagonal.StepDown
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.Packed.Rows
open Aperture.PRA.LiteralDiagonal.Model
open BeeperPA.Ordinal.Coding BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Coded OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable

theorem validConsOf (e r:M)(ve:validM e=O)(vr:validM r=O)(h:r=Z∨lessM e (head r)=Z):
    validM (consN e r)=O := by
  rw [validCons,ve,vr]
  simp only [show (O:M)≠Z from Equations.nz _,ite_eq_right,ite_false]
  rcases h with z|le
  · rw [ite_eq_left z]
  · by_cases z:r=Z
    · rw [ite_eq_left z]
    · rw [ite_eq_right z];change (if lessM e (head r)=Z then O else Z)=O;rw [ite_eq_left le]

def meshDownCheck :PR 2 :=
  let p:=PR.proj (0:Fin 2)
  let b:=one first (.proj 1)
  let a:=one second (.proj 1)
  eqIf (one validCode (two appendPR p b)) (constant 1)
    (one validCode (two appendPR p a)) (constant 1)
theorem meshDownExact (p b a:M):at2 meshDownCheck p (pairN b a)=O↔
    (validM (appendM p b)=O→validM (appendM p a)=O) := by
  unfold meshDownCheck at2
  simp only [eqIfE',oneE,twoE,Equations.proj,fE,gE,constE]
  change (if validM (appendM p (F (pairN b a)))=O then validM (appendM p (G (pairN b a))) else O)=O↔_
  rw [fstPair,sndPair]
  by_cases h:validM (appendM p b)=O <;> simp [h]

/-- Meshing, expressed by validity of the *actual concatenation*,
is inherited by every legal smaller suffix. This is precisely the
side condition needed by R's literal prefix-lift of Step. -/
theorem meshDown (p b a:M)(vb:validM (appendM p b)=O)(va:validM a=O)(le:weakM a b):
    validM (appendM p a)=O := by
  rcases le with eq|lt
  · rwa [eq]
  · apply (meshDownExact p b a).mp _ vb
    apply strongBool meshDownCheck (pairN b a)
    intro p ih
    apply (meshDownExact p b a).mpr
    intro h
    rcases splitWord p with z|⟨e,r,eq⟩
    · rw [z,appendZero];exact va
    · rw [eq,appendCons] at h ⊢
      obtain ⟨ve,vr,ho⟩:=validParts _ _ h
      have vnew:validM (appendM r a)=O:=(meshDownExact r b a).mp (ih r (eq ▸ consGrows e r)) vr
      refine validConsOf _ _ ve vnew ?_
      by_cases rz:r=Z
      · rw [rz,appendZero] at ho ⊢
        by_cases az:a=Z
        · exact .inl az
        · have bn:b≠Z:=by intro z;rw [z,lessZeroRight] at lt;exact Equations.nz _ lt.symm
          have old:lessM e (head b)=Z:=ho.resolve_left bn
          have low := headBound a b az bn lt
          exact .inr (leLower e (head b) (head a) old (low.imp Eq.symm id))
      · right
        rw [appendHead _ _ rz,←appendHead r b rz]
        exact ho.resolve_left (appendNonzero _ _ rz)

/-- R's commutation step: actual accepted right-hand receipt,
with exact concatenation-meshing at its top, has a literal PR
prefix witness at the same numerical base. -/
theorem rPrefixReceipt (s p top child k:M)
    (h:ReceiptInfo s top (appendM child (consN Z Z)) k)
    (mesh:validM (appendM p top)=O):
    ReceiptInfo (at2 prefixReceiptPR p s) (appendM p top)
      (appendM p (appendM child (consN Z Z))) k := by
  have v:=((stepLocal s).mp h.1).2.1
  have le:=stepOrder s h.1
  rw [h.2.1,h.2.2.1] at le
  rw [h.2.2.1] at v
  exact liftPrefixBounded h mesh (meshDown _ _ _ mesh v le)
#print axioms meshDown
#print axioms rPrefixReceipt
end Aperture.PRA.LiteralDiagonal.StepDown
