import StockD4FrameSort
import StockModelOrderedCat

/-! Structural exactness of the recursive canonical-frame checker. The
combined frame respects every original ordered lexical row, including
duplicate same-formula rows. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockD4FrameStructure
open Bridge Code StockSponsor.PRA
open StockD4FrameSort (frameOk checkSigned safe)
open StockD4CodeHeader (and_eval)
open StockIndexedUnifiedPRRawRoles (lenPR)
open StockModelOrderedCat (size size_zero size_cons)
open StockPairRaw (cons_eta)
variable {M : Type} [Ops M] [Model M]

theorem nil : at1 frameOk (Z : M) = O := by
  apply (safe Z).mpr
  intro i lt
  change i <ₚ size Z at lt
  rw [size_zero] at lt
  exact False.elim (noSuccZ i lt)

theorem cons (a F : M) :
    at1 frameOk (consN a F) = O ↔ at1 checkSigned a = O ∧ at1 frameOk F = O := by
  rw [safe,safe]
  have sz : at1 lenPR (consN a F) = S (at1 lenPR F) := size_cons _ _
  constructor
  · intro h
    constructor
    · have r := h Z (by rw [sz]; exact leSucc (leZ _))
      rw [valAtM_cons_Z] at r
      exact r
    · intro i hi
      have r := h (S i) (by rw [sz]; exact leSucc hi)
      rw [valAtM_cons_S] at r
      exact r
  · rintro ⟨ha,hF⟩ i hi
    rw [sz] at hi
    by_cases iz : i = Z
    · rw [iz,valAtM_cons_Z]
      exact ha
    · rw [← pos iz,valAtM_cons_S]
      exact hF _ (lePred (show S (S (P i)) ≤ₚ S (at1 lenPR F) from (pos iz).symm ▸ hi))

theorem flag (F : M) : at1 frameOk F = Z ∨ at1 frameOk F = O := by
  let v := push F Fin.elim0
  change eval frameOk v = Z ∨ eval frameOk v = O
  unfold frameOk
  by_cases e : eval (two (firstBadPR StockD4FrameSort.badRow) (one lenPR (.proj 0)) (.proj 0)) v = Z
  · right
    rw [eqIfSame _ _ _ _ _ (by rw [Equations.zero]; exact e),incE,Equations.zero]
    rfl
  · left
    rw [eqIfDiff _ _ _ _ _ (by rw [Equations.zero]; exact e),Equations.zero]

def both : PR 2 := pAnd (one frameOk (.proj 0)) (one frameOk (.proj 1))

theorem both_is (a b : M) : at2 both a b = O ↔ at1 frameOk a = O ∧ at1 frameOk b = O := by
  let v := push a (push b Fin.elim0)
  have v0 : v 0 = a := rfl
  have v1 : v 1 = b := rfl
  change eval both v = O ↔ _
  unfold both
  rw [and_eval,oneE,oneE,Equations.proj,Equations.proj,v0,v1]

theorem both_flag (a b : M) : at2 both a b = Z ∨ at2 both a b = O := by
  let v := push a (push b Fin.elim0)
  change eval both v = Z ∨ eval both v = O
  unfold both
  rw [pAndE]
  split
  · exact .inr rfl
  · exact .inl rfl

theorem eval_app (a b : M) :
    at1 frameOk (StockRawAppend.app a b) = at2 both a b := by
  let body := one frameOk StockRawAppend.appPR
  have ef (w : M) : at2 body w b = at1 frameOk (StockRawAppend.app w b) := by
    unfold at2 body
    rw [oneE]
    change at1 frameOk (at2 StockRawAppend.appPR w b) = _
    rw [StockRawAppend.app_exact]
  have aux (k : M) :
      (at1 frameOk (StockRawAppend.app k b) = O ↔ at2 both k b = O) →
      at1 frameOk (StockRawAppend.app k b) = at2 both k b := by
    intro h
    rcases flag (StockRawAppend.app k b) with w|w
    · rcases both_flag k b with y|y
      · exact w.trans y.symm
      · exact False.elim (zeroNeOne (w.symm.trans (h.mpr y)))
    · exact w.trans (h.mp w).symm
  rw [← ef]
  apply strong_induction_eq
  intro k ih
  rw [ef]
  apply aux
  by_cases q : k = Z
  · rw [q,StockRawAppend.app_zero,both_is]
    exact ⟨fun t => ⟨nil,t⟩,And.right⟩
  · let a := head k
    let u := tail k
    have kg : k = consN a u := (cons_eta k q).symm
    have ku : S u ≤ₚ k := by rw [kg]; exact consGrows _ _
    have older := ih u ku
    rw [ef] at older
    rw [kg,StockRawAppend.app_cons,cons,older,both_is,both_is,cons]
    exact ⟨fun h => ⟨⟨h.1,h.2.1⟩,h.2.2⟩,fun h => ⟨h.1.1,h.1.2,h.2⟩⟩

theorem append (a b : M) :
    at1 frameOk (StockRawAppend.app a b) = O ↔ at1 frameOk a = O ∧ at1 frameOk b = O := by
  rw [eval_app,both_is]

#print axioms cons
#print axioms append
end Aperture.PRA.StockD4FrameStructure
