import NumericBHModelRankOrder

/-! Exact relative comparison on the numerical finite support of two
terms. Only strict order on the displayed support is required. -/
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option linter.unusedSectionVars false
open scoped Classical
namespace NativeLongAsk.OrderSemantic.OpenAggregate.ModelBH
open Aperture.PRA Aperture.Bridge Aperture.Code
open NativeLongAsk.OrderSemantic.ModelAddress NativeLongAsk.FinitePlan.Numeric
variable {M : Type} [Ops M] [Model M]
local notation "Z" => (Z:M)
local notation "O" => (O:M)

def occurs (a w : M) := ∃ i,i<ₚ Packed.Rows.width w∧Packed.Rows.slot i w=a
def inUnion (w z a : M) := occurs a w∨occurs a z

structure LocalOrder (w z : M) : Prop where
  irrefl : ∀ a,inUnion w z a→lessM a a≠O
  trans : ∀ a b c,inUnion w z a→inUnion w z b→inUnion w z c→lessM a b=O→lessM b c=O→lessM a c=O
  tri : ∀ a b,inUnion w z a→inUnion w z b→lessM a b=O∨a=b∨lessM b a=O

theorem localAsymm {w z a b : M} (h : LocalOrder w z) (ha : inUnion w z a) (hb : inUnion w z b)
    (lt : lessM a b=O) : lessM b a≠O := fun he=>h.irrefl a ha (h.trans a b a ha hb ha lt he)

def countBelow (a w : M) := rankCountM actualLessPR3 (Packed.Rows.width w) w a Z
def rankUnion (w z a : M) := countBelow a w⊕ₚ countBelow a z

theorem widthRankMono {w z a b : M} (h : LocalOrder w z) (ha : inUnion w z a) (hb : inUnion w z b)
    (lt : lessM a b=O) :
    countBelow a w≤ₚ countBelow b w ∧ countBelow a z≤ₚ countBelow b z := by
  constructor <;> apply rankCountMono <;> intro i hi e <;> rw [actualLessModel] at e ⊢
  · exact h.trans _ _ _ (Or.inl ⟨i,hi,rfl⟩) ha hb e lt
  · exact h.trans _ _ _ (Or.inr ⟨i,hi,rfl⟩) ha hb e lt

theorem rankUnionStrict {w z a b : M} (h : LocalOrder w z) (ha : inUnion w z a) (hb : inUnion w z b)
    (lt : lessM a b=O) : rankUnion w z a<ₚ rankUnion w z b := by
  obtain ⟨hmw,hmz⟩:=widthRankMono h ha hb lt
  rcases ha with ⟨i,hi,e⟩|⟨i,hi,e⟩
  · have hw : countBelow a w<ₚ countBelow b w := by
      apply rankCountStrict _ _ _ _ _ _ _ _ i hi
      · intro j hj ev
        rw [actualLessModel] at ev ⊢
        exact h.trans _ _ _ (Or.inl ⟨j,hj,rfl⟩) (Or.inl ⟨i,hi,e⟩) hb ev lt
      · rw [actualLessModel,e];exact h.irrefl _ (Or.inl ⟨i,hi,e⟩)
      · rw [actualLessModel,e];exact lt
    unfold rankUnion LTh at *
    rw [←addSucc]
    exact leTrans (leAddRight hw _) (leAddLeft _ hmz)
  · have hz : countBelow a z<ₚ countBelow b z := by
      apply rankCountStrict _ _ _ _ _ _ _ _ i hi
      · intro j hj ev
        rw [actualLessModel] at ev ⊢
        exact h.trans _ _ _ (Or.inr ⟨j,hj,rfl⟩) (Or.inr ⟨i,hi,e⟩) hb ev lt
      · rw [actualLessModel,e];exact h.irrefl _ (Or.inr ⟨i,hi,e⟩)
      · rw [actualLessModel,e];exact lt
    unfold rankUnion LTh at *
    rw [←addS]
    exact leTrans (leAddRight hmw _) (leAddLeft _ hz)

theorem rankUnionCompare {w z a b : M} (h : LocalOrder w z) (ha : inUnion w z a) (hb : inUnion w z b) :
    rankUnion w z a<ₚ rankUnion w z b ↔ lessM a b=O := by
  refine ⟨?_,rankUnionStrict h ha hb⟩
  intro lt
  rcases h.tri a b ha hb with ab|e|ba
  · exact ab
  · exact False.elim (Packed.notLT _ (e ▸ lt))
  · exact False.elim (Packed.notLT _ (leTrans lt (leTrans (leStep _) (rankUnionStrict h hb ha ba))))

theorem countOwn {w z i : M} (h : LocalOrder w z)
    (sorted : ∀ j,j<ₚ Packed.Rows.width w→∀ k,k<ₚ Packed.Rows.width w→j<ₚ k→lessM (Packed.Rows.slot j w) (Packed.Rows.slot k w)=O)
    (hi : i<ₚ Packed.Rows.width w) : countBelow (Packed.Rows.slot i w) w=i := by
  apply rankCountExactCut _ _ _ _ _ _ (leTrans (leStep _) hi)
  intro j hj
  rw [actualLessModel]
  refine ⟨?_,fun lt=>sorted j hj i hi lt⟩
  intro lt
  rcases Packed.leOrLt i j with ij|ji
  · rcases Packed.ltOrEq ij with str|e
    · exact False.elim (localAsymm h (Or.inl ⟨i,hi,rfl⟩) (Or.inl ⟨j,hj,rfl⟩) (sorted i hi j hj str) lt)
    · subst j
      exact False.elim (h.irrefl _ (Or.inl ⟨i,hi,rfl⟩) lt)
  · exact ji

theorem crossSlotUnion {w z i : M} (h : LocalOrder w z)
    (sorted : ∀ j,j<ₚ Packed.Rows.width w→∀ k,k<ₚ Packed.Rows.width w→j<ₚ k→lessM (Packed.Rows.slot j w) (Packed.Rows.slot k w)=O)
    (hi : i<ₚ Packed.Rows.width w) :
    Packed.Rows.slot i (crossRanksM actualLessPR3 (Packed.Rows.width w) w z Z)=rankUnion w z (Packed.Rows.slot i w) := by
  rw [crossRanksSlot _ _ _ _ _ hi,rankUnion,countOwn h sorted hi]
  rfl

theorem LocalOrder.swap {w z : M} (h : LocalOrder w z) : LocalOrder z w where
  irrefl a ha:=h.irrefl a (Or.symm ha)
  trans a b c ha hb hc:=h.trans a b c (Or.symm ha) (Or.symm hb) (Or.symm hc)
  tri a b ha hb:=h.tri a b (Or.symm ha) (Or.symm hb)

theorem crossSlotUnionRev {w z i : M} (h : LocalOrder w z)
    (sorted : ∀ j,j<ₚ Packed.Rows.width z→∀ k,k<ₚ Packed.Rows.width z→j<ₚ k→lessM (Packed.Rows.slot j z) (Packed.Rows.slot k z)=O)
    (hi : i<ₚ Packed.Rows.width z) :
    Packed.Rows.slot i (crossRanksM actualLessPR3 (Packed.Rows.width z) z w Z)=rankUnion w z (Packed.Rows.slot i z) := by
  rw [crossSlotUnion h.swap sorted hi,rankUnion,rankUnion,addComm]

#print axioms rankUnionCompare
#print axioms crossSlotUnion
#print axioms crossSlotUnionRev
end NativeLongAsk.OrderSemantic.OpenAggregate.ModelBH

