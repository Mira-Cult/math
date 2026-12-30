import OriginalSeedRecoder.Arithmetic.PRAOrder

/-! Arithmetic seam of the actual reverse-heap inference loop.
Both canonical Cut children are earlier table rows in every PRA model;
positivity and the actual heap cap are essential. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockModelReverseHeap
variable {M : Type} [Ops M] [Model M]

def child (j arm : M) : M := (j ⊕ₚ j) ⊕ₚ arm
def order (K j : M) : M := K ⊖ₚ S j

theorem original_index (K j : M) (room : S j ≤ₚ K) :
    K ⊖ₚ S (order K j) = j := by
  have h := invSub (S j) K room
  change S j ⊕ₚ order K j = K at h
  have e : S (order K j) ⊕ₚ j = K := by
    rw [addSucc,addComm (order K j) j,← addSucc,h]
  calc
    K ⊖ₚ S (order K j) = (S (order K j) ⊕ₚ j) ⊖ₚ S (order K j) :=
      congrArg (fun x => x ⊖ₚ S (order K j)) e.symm
    _ = j := cancelLeft _ _

theorem child_later_address (j arm : M) (live : j ≠ Z) : S j ≤ₚ child j arm := by
  unfold child
  have e : j ⊕ₚ j = S (j ⊕ₚ P j) := by
    conv => lhs; rhs; rw [← pos live]
    rw [addS]
  rw [e]
  exact leTrans (leSucc (leParts j (P j))) (leParts _ _)

theorem reversed {K j k : M} (later : S j ≤ₚ k) (room : S k ≤ₚ K) :
    S (order K k) ≤ₚ order K j := by
  have forward : S (S j) ≤ₚ S k := leSucc later
  let d := S k ⊖ₚ S (S j)
  let z := K ⊖ₚ S k
  have a : S (S j) ⊕ₚ d = S k := invSub _ _ forward
  have b : S k ⊕ₚ z = K := invSub _ _ room
  have h : K = S j ⊕ₚ S (d ⊕ₚ z) := by
    rw [← b,← a,addAssoc,addSucc,← addS]
  have q : order K j = S (d ⊕ₚ z) := by
    unfold order
    rw [h,cancelLeft]
  rw [q]
  exact leSucc (leParts' d z)

theorem child_earlier (K j arm : M) (live : j ≠ Z) (cap : S (child j arm) ≤ₚ K) :
    S (order K (child j arm)) ≤ₚ order K j :=
  reversed (child_later_address j arm live) cap

#print axioms original_index
#print axioms child_earlier
end Aperture.PRA.StockModelReverseHeap

