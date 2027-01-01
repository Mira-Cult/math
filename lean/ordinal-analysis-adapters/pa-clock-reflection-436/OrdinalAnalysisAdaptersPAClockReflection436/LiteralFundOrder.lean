import OrdinalAnalysisAdaptersPAClockReflection436.LiteralFundModel

/-! The authored fundamental-sequence routine strictly decreases every
nonzero raw tree, including nonstandard codes. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
namespace Aperture.PRA.LiteralDiagonal.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Course Aperture.PRA.Packed.Rows
open Aperture.Bridge Aperture.Code
open BeeperPA.Ordinal.Coding BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
variable {M : Type} [Ops M] [Aperture.PRA.Model M]
attribute [local instance] Classical.propDecidable

theorem fundZero (n : M) : fundM Z n=Z := by rw [fundM,dataZero];exact sndZ

theorem fundCons (n e r : M) : fundM (consN e r) n =
    if r=Z then if e=Z then Z else
      if succM e n=Z then consN (fundM e n) Z else copiesM (S n) (fundM e n) Z
    else consN e (fundM r n) := by
  unfold fundM
  rw [dataCons]
  by_cases hr : r=Z
  · rw [ite_eq_left hr]
    by_cases he : e=Z
    · rw [ite_eq_left he,sndPair,ite_eq_left hr,ite_eq_left he]
    · rw [ite_eq_right he,sndPair,ite_eq_left hr,ite_eq_right he];rfl
  · rw [ite_eq_right hr,sndPair,ite_eq_right hr];rfl

theorem headLower (e f r s : M) (h:lessM e f=O) : lessM (consN e r) (consN f s)=O := by
  have ne : e≠f := by intro he;rw [he,lessIrreflexive] at h;exact Equations.nz _ h.symm
  rw [lessCons,ite_eq_right ne,h]

theorem fundDrop (a n : M) (ha : a≠Z) : lessM (fundM a n) a=O := by
  let p : PR 2 := chooseZero (.proj 0) (constant 1)
    (two rawLess (one second (two dataPR (.proj 0) (.proj 1))) (.proj 0))
  have ex (i : M) : at2 p i n=O ↔ (i≠Z→lessM (fundM i n) i=O) := by
    unfold at2 p
    simp only [chooseE,constE,twoE,oneE,gE,Equations.proj]
    change cond i O (lessM (fundM i n) i)=O ↔ _
    by_cases hi : i=Z
    · rw [hi,condZ];simp
    · rw [condNZ hi];exact ⟨fun h _=>h,fun h=>h hi⟩
  apply (ex a).mp _ ha
  apply strongBool
  intro i ih
  apply (ex i).mpr
  intro hn
  rcases splitWord i with iz|⟨e,r,ic⟩
  · exact False.elim (hn iz)
  · rw [ic,fundCons]
    by_cases hr : r=Z
    · rw [ite_eq_left hr]
      by_cases he : e=Z
      · rw [ite_eq_left he];exact lessZeroLeft _ (Equations.nz _)
      · rw [ite_eq_right he]
        have lt := (ex e).mp (ih e (ic ▸ leSucc (fstSmall e r))) he
        by_cases hs : succM e n=Z
        · rw [ite_eq_left hs];exact headLower _ _ _ _ lt
        · rw [ite_eq_right hs,copiesSucc];exact headLower _ _ _ _ lt
    · rw [ite_eq_right hr,lessCons,ite_eq_left rfl]
      exact (ex r).mp (ih r (ic ▸ consGrows e r)) hr

#print axioms fundDrop
end Aperture.PRA.LiteralDiagonal.Model
