import OriginalSeedRecoder.Transport.PrinterControl

/-! Rank and allowance inequalities use only the unannotated proof field.
    Some packed inputs (including zero) are malformed. For tag zero the
    rank is defined to be zero as well, and the dispatcher never recurses. -/
namespace Aperture.PRA.Finite.Printer
open Bridge Code
open Graded.PrimitiveDescent
open Graded.PrimitiveDescent.Walk
variable {M : Type} [Ops M] [Model M]

def rankN (i : M) := cond (tagN i) Z (F i)
def rankP : E := chooseZero (left (left arg)) .zero (left arg)

theorem rankAt (i : M) : at1 rankP i = rankN i := by
  simp only [at1,rankP,rankN,tagN,pra_eval]

theorem rankLE (i : M) : rankN i ≤ₚ F i := by
  unfold rankN
  by_cases h : tagN i = Z
  · rw [h,condZ];exact leZ _
  · rw [condNZ h];exact leR _

theorem pairedSum (i : M) : F i ⊕ₚ G i ≤ₚ i := by
  have e : F i ⊕ₚ G i ≤ₚ pairN (F i) (G i) := leTrans (tri_ge _) (leParts _ _)
  rw [pair_decode] at e
  exact e

theorem fieldR (i : M) : G i ≤ₚ i := leTrans (leParts' _ _) (pairedSum i)
theorem fieldL (i : M) : F i ≤ₚ i := leTrans (leParts _ _) (pairedSum i)

theorem size (K : Kit) (i : M) (h : tagN i ≠ Z) :
    S (F (childA K i) ⊕ₚ F (childB K i)) ≤ₚ F i := by
  rw [childA,childB,fstPair,fstPair]
  apply leTrans (leSucc (pairedSum (blockN i)))
  apply leTrans (leSucc (fieldR (G (F i))))
  have t := pairedSum (F i)
  have k : S Z ≤ₚ F (F i) := by
    change S Z ≤ₚ tagN i
    rw [←pos h];exact leSucc (leZ _)
  have w := leAddRight k (G (F i))
  rw [addSucc,addZero] at w
  exact leTrans w t

theorem drops (K : Kit) (i : M) (h : tagN i ≠ Z) :
    rankN (childA K i) <ₚ rankN i ∧ rankN (childB K i) <ₚ rankN i := by
  have s := size K i h
  rw [show rankN i = F i from condNZ h _ _]
  exact ⟨leTrans (leSucc (leTrans (rankLE _) (leParts _ _))) s,
    leTrans (leSucc (leTrans (rankLE _) (leParts' _ _))) s⟩

theorem mid (x y u v : M) :
    (x ⊕ₚ y) ⊕ₚ (u ⊕ₚ v) = (x ⊕ₚ u) ⊕ₚ (y ⊕ₚ v) := by
  rw [addAssoc,← addAssoc y u,addComm y u,addAssoc u,addAssoc x u]

theorem quadrupleAdd (x y : M) : quadruple (x ⊕ₚ y) = quadruple x ⊕ₚ quadruple y := by
  unfold quadruple
  rw [mid x y x y,mid (x ⊕ₚ x) (y ⊕ₚ y) (x ⊕ₚ x) (y ⊕ₚ y)]

theorem quadrupleSucc (x : M) :
    quadruple (S x) = S (S (S (S (quadruple x)))) := by
  simp only [quadruple,addSucc,addS]

theorem splitLE {a b c d : M} (h : a ≤ₚ b) (k : c ≤ₚ d) : a ⊕ₚ c ≤ₚ b ⊕ₚ d :=
  leTrans (leAddRight h _) (leAddLeft _ k)

theorem quadMono {x y : M} (h : x ≤ₚ y) : quadruple x ≤ₚ quadruple y :=
  splitLE (splitLE h h) (splitLE h h)

theorem slack {x y z a b : M} (h : S (x ⊕ₚ y) ≤ₚ z)
    (u : a ≤ₚ quadruple x) (v : b ≤ₚ quadruple y) :
    S (S a) ⊕ₚ S (S b) ≤ₚ quadruple z := by
  apply leTrans _ (quadMono h)
  rw [quadrupleSucc,quadrupleAdd,addSucc,addSucc,addS,addS]
  exact leSucc (leSucc (leSucc (leSucc (splitLE u v))))

#print axioms drops
#print axioms slack
end Aperture.PRA.Finite.Printer