import PRALogic.ModelAutomation.LeastSelection
import PRALogic.Completeness

/-! The literal bounded-acceptance conditional order. Every model proof
below is over arbitrary PRA number models, not only the standard numbers.
The accepted proof predicate can be any unary PR program (one means
acceptance). -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.Packed.ConditionalOrder
open Aperture.Bridge Aperture.Code
open scoped Aperture.PRA.Packed

def liftCheck (p : PR 1) : PR 2 := one p (.proj 0)
def seenProgram (p : PR 1) : PR 1 :=
  two (earlierAccept (liftCheck p)) (inc (.proj 0)) .zero
def lessProgram (p : PR 1) : PR 2 :=
  ltIf (.proj 0) (.proj 1)
    (chooseZero (one (seenProgram p) (.proj 0)) (constant 1) .zero)
    (ltIf (.proj 1) (.proj 0)
      (chooseZero (one (seenProgram p) (.proj 1)) .zero (constant 1)) .zero)

section Model
variable {M : Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

theorem liftCheckM (p : PR 1) (a b : M) :
    at2 (liftCheck p) a b = at1 p a := by
  unfold liftCheck at2
  rw [oneE,Equations.proj]
  rfl

theorem earlierBit (p : PR 2) (q n : M) :
    earlierM p n q = Z ∨ earlierM p n q = O := by
  refine Model.induction (fun n => earlierM p n q = Z ∨ earlierM p n q = O) ?_ ?_ ?_ n
  · unfold earlierM; pra_matrix
  · exact Or.inl (earlierZero _ _)
  · intro n _
    rw [earlierSucc]
    split
    · split
      · exact Or.inr rfl
      · exact Or.inl rfl
    · exact Or.inr rfl

theorem seenModel (p : PR 1) (n : M) :
    at1 (seenProgram p) n = earlierM (liftCheck p) (S n) Z := by
  unfold seenProgram at1 earlierM at2
  rw [twoE,incE,Equations.proj,Equations.zero]
  rfl

theorem seenRejects (p : PR 1) (i n : M) (hit : at1 p i = O) (le : i ≤ₚ n) :
    at1 (seenProgram p) n = O := by
  have h : i <ₚ S n := leSucc le
  have ok : at2 (liftCheck p) i Z = O := by rw [liftCheckM,hit]
  have nz := earlierRejects (liftCheck p) Z i (S n) ok h
  rw [seenModel]
  exact (earlierBit (liftCheck p) Z (S n)).resolve_left nz

theorem lessReverse (p : PR 1) (x y : M) (lt : y <ₚ x)
    (hit : at1 (seenProgram p) y = O) : at2 (lessProgram p) x y = O := by
  have le : y ≤ₚ x := leTrans (leStep _) lt
  unfold lessProgram at2
  rw [ltIfNo _ _ _ _ _ (by rw [Equations.proj,Equations.proj]; exact le)]
  rw [ltIfYes _ _ _ _ _ (by rw [Equations.proj,Equations.proj]; exact lt)]
  rw [chooseE,oneE,Equations.proj]
  change cond (at1 (seenProgram p) y) _ _ = O
  rw [hit]
  change cond (S Z) _ _ = O
  rw [condNZ (Equations.nz Z),constE]
  rfl

theorem earlierMonotone (p : PR 2) (q i j : M)
    (hit : earlierM p i q = O) (le : i ≤ₚ j) : earlierM p j q = O := by
  refine Model.induction (fun j => i ≤ₚ j → earlierM p j q = O) ?_ ?_ ?_ j le
  · unfold LEq earlierM; pra_matrix
  · intro hz
    have iz : i = Z := by
      rcases ltOrEq hz with l|e
      · exact False.elim (notLT i (leTrans l (leZ i)))
      · exact e
    rw [iz,earlierZero] at hit
    exact False.elim (Equations.nz Z hit.symm)
  · intro j ih hj
    rcases ltOrEq hj with l|e
    · have yes := ih (lePred l)
      rw [earlierSucc,yes,ite_eq_right (show (O:M)≠Z from Equations.nz Z)]
    · exact e ▸ hit

theorem seenMono (p : PR 1) (x y : M) (le : x ≤ₚ y)
    (hit : at1 (seenProgram p) x = O) : at1 (seenProgram p) y = O := by
  rw [seenModel] at hit ⊢
  exact earlierMonotone (liftCheck p) Z (S x) (S y) hit (leSucc le)

theorem seenBit (p : PR 1) (x : M) :
    at1 (seenProgram p) x = Z ∨ at1 (seenProgram p) x = O := by
  rw [seenModel]
  exact earlierBit _ _ _

theorem seenFalseDown (p : PR 1) (x y : M) (le : x ≤ₚ y)
    (none : at1 (seenProgram p) y = Z) : at1 (seenProgram p) x = Z := by
  rcases seenBit p x with h|h
  · exact h
  · have e:=seenMono p x y le h
    rw [none] at e
    exact False.elim (Equations.nz Z e.symm)

theorem lessForward (p : PR 1) (x y : M) (lt : x <ₚ y)
    (no : at1 (seenProgram p) x = Z) : at2 (lessProgram p) x y = O := by
  unfold lessProgram at2
  rw [ltIfYes _ _ _ _ _ (by rw [Equations.proj,Equations.proj];exact lt)]
  rw [chooseE,oneE,Equations.proj]
  change cond (at1 (seenProgram p) x) _ _ = O
  rw [no,condZ,constE]
  rfl

theorem lessExact (p : PR 1) (x y : M) :
    at2 (lessProgram p) x y = O ↔
      (x <ₚ y ∧ at1 (seenProgram p) x = Z) ∨
      (y <ₚ x ∧ at1 (seenProgram p) y = O) := by
  constructor
  · intro h
    rcases leOrLt x y with le|rev
    · rcases ltOrEq le with lt|eq
      · left
        refine ⟨lt,?_⟩
        unfold lessProgram at2 at h
        rw [ltIfYes _ _ _ _ _ (by rw [Equations.proj,Equations.proj];exact lt),
          chooseE,oneE,Equations.proj] at h
        change cond (at1 (seenProgram p) x) _ _ = O at h
        rcases seenBit p x with no|yes
        · exact no
        · rw [yes] at h
          change cond (S Z) _ _ = O at h
          rw [condNZ (Equations.nz Z),Equations.zero] at h
          exact False.elim (Equations.nz Z h.symm)
      · subst y
        unfold lessProgram at2 at h
        rw [ltIfNo _ _ _ _ _ (by rw [Equations.proj,Equations.proj];exact leR _),
            ltIfNo _ _ _ _ _ (by rw [Equations.proj,Equations.proj];exact leR _),
            Equations.zero] at h
        exact False.elim (Equations.nz Z h.symm)
    · right
      refine ⟨rev,?_⟩
      have le : y ≤ₚ x := leTrans (leStep _) rev
      unfold lessProgram at2 at h
      rw [ltIfNo _ _ _ _ _ (by rw [Equations.proj,Equations.proj];exact le),
          ltIfYes _ _ _ _ _ (by rw [Equations.proj,Equations.proj];exact rev),
          chooseE,oneE,Equations.proj] at h
      change cond (at1 (seenProgram p) y) _ _ = O at h
      rcases seenBit p y with no|yes
      · rw [no,condZ,Equations.zero] at h
        exact False.elim (Equations.nz Z h.symm)
      · exact yes
  · rintro (⟨lt,no⟩|⟨lt,yes⟩)
    · exact lessForward _ _ _ lt no
    · exact lessReverse _ _ _ lt yes

theorem finiteCutExact (p : PR 1) (x y : M) (no : at1 (seenProgram p) y = Z) :
    at2 (lessProgram p) x y = O ↔ x <ₚ y := by
  rw [lessExact]
  constructor
  · rintro (⟨h,_⟩|⟨_,h⟩)
    · exact h
    · rw [no] at h
      exact False.elim (Equations.nz Z h.symm)
  · intro h
    exact Or.inl ⟨h,seenFalseDown p x y (leTrans (leStep _) h) no⟩

theorem successorLess (x : M) : x <ₚ S x := leR _

theorem tailDescends (p : PR 1) (seed n : M) (hit : at1 p seed = O) :
    at2 (lessProgram p) (S (seed ⊕ₚ n)) (seed ⊕ₚ n) = O :=
  lessReverse p _ _ (successorLess _) (seenRejects p _ _ hit (leParts _ _))

end Model

namespace Object
open Aperture.PRA.Object
def accepted (p : PR 1) (x : Tm) : Fm := .eq (Tm.one p x) (Tm.succ Tm.zero)
def tailDescentMatrix (p : PR 1) : Fm :=
  let x := Tm.two plus (.var 0) (.var 1)
  .imp (accepted p (.var 0)) (.eq (Tm.two (lessProgram p) x.succ x) (.succ .zero))

theorem literalTailDescent (p : PR 1) : Derives plain [] (tailDescentMatrix p) := by
  apply complete
  intro M _ _ Γ v _
  simp only [tailDescentMatrix,accepted,Fm.holds,Tm.valOne,Tm.valTwo,Tm.valSucc,Tm.valZero,Tm.val]
  intro h
  change at2 (lessProgram p) (S (at2 plus (v 0) (v 1))) (at2 plus (v 0) (v 1)) = O
  change at1 p (v 0)=O at h
  have e : at2 plus (v 0) (v 1) = v 0 ⊕ₚ v 1 := by rw [addComm]; rfl
  rw [e]
  exact tailDescends p _ _ h
def graphDescentMatrix (p : PR 1) : Fm :=
  .imp (accepted p (.var 0))
    (.imp (.eq (Tm.two plus (.var 0) (.var 1)) (.var 2))
      (.imp (.eq (Tm.two plus (.var 0) (.succ (.var 1))) (.var 3))
        (.eq (Tm.two (lessProgram p) (.var 3) (.var 2)) (.succ .zero))))

theorem literalGraphDescent (p : PR 1) : Derives plain [] (graphDescentMatrix p) := by
  apply complete
  intro M _ _ Γ ν _
  simp only [graphDescentMatrix,accepted,Fm.holds,Tm.valOne,Tm.valTwo,Tm.valSucc,Tm.valZero,Tm.val]
  intro h a b
  change at1 p (ν 0)=O at h
  change at2 plus (ν 0) (ν 1)=ν 2 at a
  change at2 plus (ν 0) (S (ν 1))=ν 3 at b
  change at2 (lessProgram p) (ν 3) (ν 2)=O
  rw [←a,←b]
  have ea : at2 plus (ν 0) (ν 1)=ν 0⊕ₚν 1 := by rw [addComm];rfl
  have eb : at2 plus (ν 0) (S (ν 1))=ν 0⊕ₚS (ν 1) := by rw [addComm];rfl
  rw [ea,eb,addS]
  exact tailDescends p _ _ h

def naturalLess : PR 2 := ltIf (.proj 0) (.proj 1) (constant 1) .zero

theorem naturalLessModel {M : Type} [Ops M] [Model M] (x y : M) :
    at2 naturalLess x y = O ↔ x <ₚ y := by
  rcases leOrLt y x with le|lt
  · unfold naturalLess at2
    rw [ltIfNo _ _ _ _ _ (by rw [Equations.proj,Equations.proj];exact le),Equations.zero]
    exact ⟨fun h=>False.elim (Equations.nz Z h.symm),fun h=>False.elim (notLT _ (leTrans h le))⟩
  · unfold naturalLess at2
    rw [ltIfYes _ _ _ _ _ (by rw [Equations.proj,Equations.proj];exact lt),constE]
    exact ⟨fun _=>lt,fun _=>rfl⟩

def finiteCutMatrix (p : PR 1) : Fm :=
  let h := Fm.eq (Tm.one (seenProgram p) (.var 1)) .zero
  let a := Fm.eq (Tm.two (lessProgram p) (.var 0) (.var 1)) (.succ .zero)
  let b := Fm.eq (Tm.two naturalLess (.var 0) (.var 1)) (.succ .zero)
  .imp h (.conj (.imp a b) (.imp b a))

theorem literalFiniteCut (p : PR 1) : Derives plain [] (finiteCutMatrix p) := by
  apply complete
  intro M _ _ Γ ν _
  simp only [finiteCutMatrix,Fm.conj,Fm.neg,Fm.holds,Tm.valOne,Tm.valTwo,Tm.valSucc,Tm.valZero,Tm.val]
  intro no
  change at1 (seenProgram p) (ν 1)=Z at no
  have e:= (finiteCutExact p (ν 0) (ν 1) no).trans (naturalLessModel (ν 0) (ν 1)).symm
  change ¬ ((at2 (lessProgram p) (ν 0) (ν 1)=O → at2 naturalLess (ν 0) (ν 1)=O) →
    (at2 naturalLess (ν 0) (ν 1)=O → at2 (lessProgram p) (ν 0) (ν 1)=O) → False)
  intro h
  exact h e.mp e.mpr
#print axioms literalGraphDescent
#print axioms literalFiniteCut
#print axioms literalTailDescent
end Object
end Aperture.PRA.Packed.ConditionalOrder
