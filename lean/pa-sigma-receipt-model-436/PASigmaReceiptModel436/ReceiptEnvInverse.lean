import PASigmaReceiptModel436.ReceiptModelIntro
import PRALogic.ModelAutomation.PackedInduction

/-! Inverse of the exact receipt environment guard in arbitrary PRA
models, including every nonstandard index. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.BoundedGuard Aperture.PRA.Packed.WordIndex Aperture.PRA.Packed.Rows
open Aperture.Code Aperture.Bridge Aperture.Code.BoundedReceiptGuard
open scoped Aperture.PRA.Packed
variable {M : Type} [Ops M] [Aperture.PRA.Model M]
local notation "⟦" f "," n "⟧" => at1 f n
attribute [local instance] Classical.propDecidable

theorem lengthWidth (w : M) : at1 wordLengthPR w=width w := by
  let p : PR 1 := eqIf (one wordLengthPR (.proj 0)) (two countCode (.proj 0) (.proj 0)) (constant 1) .zero
  have ex (w : M) : at1 p w=O ↔ at1 wordLengthPR w=width w := by
    unfold at1 p
    rw [eqIfE',oneE,twoE,Equations.proj,constE,Equations.zero]
    change (if at1 wordLengthPR w=at2 countCode w w then O else Z)=O ↔ at1 wordLengthPR w=width w
    rw [←widthE]
    change (if at1 wordLengthPR w=width w then O else Z)=O ↔ _
    split <;> simp_all [show (Z:M)≠O from fun h=>Equations.nz _ h.symm]
  apply (ex w).mp
  apply strongBool1
  intro w ih
  apply (ex w).mpr
  rcases splitWord w with z|⟨a,r,h⟩
  · rw [z,lengthZero,widthNil]
  · rw [h,lengthCons,widthCons,(ex r).mp (ih r (h ▸ consGrows a r))]

theorem getOutside (i w : M) (h : at1 wordLengthPR w≤ₚ i) : at2 wordGetDPR i w=Z := by
  rw [lengthWidth] at h
  rw [wordGetE];exact outside h

theorem envCheckModelOut (P:M→Prop) (owner x v e f:E) (n : M)
    (h : holdsM P owner n (envCheck x v e f)) :
    ∀ i : M, at2 wordGetDPR i ⟦f,n⟧ = if i=⟦x,n⟧ then ⟦v,n⟧ else at2 wordGetDPR i ⟦e,n⟧ := by
  intro i
  let a:=⟦x,n⟧
  let u:=⟦e,n⟧
  let w:=⟦f,n⟧
  let bound:=a ⊕ₚ (at1 wordLengthPR u ⊕ₚ at1 wordLengthPR w)
  by_cases hi : i<ₚ S bound
  · unfold envCheck at h
    have hh := h i (by simpa only [runIncM,runAddM,runLenM] using hi)
    change ⟦get (F I) (up f),pairN i n⟧=⟦eqIf (F I) (up x) (up v) (get (F I) (up e)),pairN i n⟧ at hh
    simp only [runGetM,runFM,runIM,fstPair,runUpM] at hh
    unfold at1 at hh
    rw [eqIfE'] at hh
    simp only [show eval (F I) (push (pairN i n) Fin.elim0)=i from by change at1 (F I) (pairN i n)=i;simp [fstPair],
      show eval (up x) (push (pairN i n) Fin.elim0)=⟦x,n⟧ from runUpM x i n,
      show eval (up v) (push (pairN i n) Fin.elim0)=⟦v,n⟧ from runUpM v i n,
      show eval (get (F I) (up e)) (push (pairN i n) Fin.elim0)=at2 wordGetDPR i ⟦e,n⟧ from by change at1 (get (F I) (up e)) (pairN i n)=_;simp [fstPair]] at hh
    exact hh
  · have hs : S bound≤ₚ i := (leOrLt (S bound) i).resolve_right hi
    have ha : a≤ₚ bound := leParts _ _
    have hu : at1 wordLengthPR u≤ₚ bound := leTrans (leParts _ _) (leParts' _ _)
    have hw : at1 wordLengthPR w≤ₚ bound := leTrans (leParts' _ _) (leParts' _ _)
    have ne : i≠a := by
      intro eq;rw [eq] at hs
      exact (notLT a) (leTrans (leSucc ha) hs)
    rw [ite_eq_right ne,getOutside _ _ (leTrans (leTrans hw (leStep bound)) hs),getOutside _ _ (leTrans (leTrans hu (leStep bound)) hs)]

#print axioms lengthWidth
#print axioms envCheckModelOut
end PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
