import L2Logic.RCA0NumberRenaming
import OrdinalAnalysisAdaptersGroundReader436.TupleComparison
import OrdinalAnalysisAdaptersGroundReader436.RestrictedPairUnique
/-! The actual successor-dimension tuple continuation, reduced to
the previously checked one-dimensional comparison by literal
source-variable renaming, not host equality of PR functions. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
namespace Ground.Tuple.Edge
open L2Logic.L2 L2Logic.RCA0 L2Logic.RCA0.Context LogicCommon.Hilbert
open L2Logic.ACA0.Context (graph)
open L2Logic.ACA0.PRWellFoundedness
open PALogic.Spec.PA (Term)

private def shift (x : Nat) : Nat :=
  if x=1 then 17 else if x=2 then 16 else if 12≤x then x+6 else x

private theorem shiftInject : Function.Injective shift := by
  intro x y h
  by_cases hx : x=1 <;> by_cases hy : y=1 <;>
    by_cases hx2 : x=2 <;> by_cases hy2 : y=2 <;>
    by_cases hxl : 12≤x <;> by_cases hyl : 12≤y <;>
    simp [shift,hx,hy,hx2,hy2,hxl,hyl] at h <;> omega

private def rawBase := graph (predicate 0) (pairTerms (v 16) (v 17)) (v 15)
private def goodBase := graph (predicate 0) (pairTerms (v 16) (v 17)) (.num 1)
private def body := Form.and (Form.and (value lastY 16) (value lastX 17)) rawBase
private def e17 := Form.ex0 17 body
private def answer := Form.and (value (tails (predicate 0)) 15) (.eq (v 15) (.num 1))
private def input := returns (tails (predicate 0)) 15 (.num 1)

private theorem renamedComparison :
    Derives false (.imp goodBase (.lt (v 16) (v 17))) := by
  exact L2Logic.RCA0.Rename.derives shift shiftInject comparisonLaw

private theorem tailValue : value (tails (predicate 0)) 15 = .ex0 16 e17 := rfl

private theorem safe {x : Nat} {t : Term} {p : Form}
    (h : L2Logic.ACA0.safe0 x t p=true) : SafeSubst0 x t p :=
  (L2Logic.ACA0.safe0_exact _ _ _).mp h

private theorem substituteAnswer :
    Derives false (.imp (.eq (v 15) (.num 1)) (.imp rawBase goodBase)) :=
  .ax (.eqSubst 15 (v 15) (.num 1) rawBase) ⟨safe rfl,safe rfl⟩ trivial

/-- This is precisely the fifth missing field of the original PairReads
interface, with the literal compiler's variables and all graph binders. -/
theorem actualContinuation :
    Derives false (.imp (returns (tails (predicate 0)) 15 (.num 1)) tailStrict) := by
  change D [] (.imp input tailStrict)
  apply introImp
  have d : D [input] input := hyp (by simp)
  apply ex0Elim d _ _ (by decide)
  · let Γ := [input,answer]
    have row : D Γ answer := hyp (by simp [Γ])
    have actual := left row
    rw [tailValue] at actual
    apply ex0Elim actual _ _ (by decide)
    · have e : D (Γ++[e17]) e17 := hyp (by simp)
      apply ex0Elim e _ _ (by decide)
      · let Δ := Γ ++ [e17,body]
        have r : D Δ body := hyp (by simp [Δ])
        have out : D Δ (.eq (v 15) (.num 1)) := right (hyp (p:=answer) (by simp [Δ,Γ]))
        have represented := mp (mp (lift substituteAnswer) out) (right r)
        have less := mp (lift renamedComparison) represented
        apply ex0Self 16
        apply ex0Self 17
        exact pair (left r) less
      · intro p hp
        simp [Γ] at hp
        rcases hp with rfl|rfl|rfl <;> decide
    · intro p hp
      simp [Γ] at hp
      rcases hp with rfl|rfl <;> decide
  · intro p hp
    obtain rfl:=List.mem_singleton.mp hp
    decide

open L2Logic.CodedOmega (pairFormula)

private def swapShift (cut : Nat) (x : Nat) : Nat :=
  if x=1 then 2 else if x=2 then 1 else if cut≤x then x+1 else x

private theorem swapShiftInject (cut : Nat) (h : 2<cut) :
    Function.Injective (swapShift cut) := by
  intro x y e
  by_cases hx : x=1 <;> by_cases hy : y=1 <;>
    by_cases hx2 : x=2 <;> by_cases hy2 : y=2 <;>
    by_cases hxl : cut≤x <;> by_cases hyl : cut≤y <;>
    simp [swapShift,hx,hy,hx2,hy2,hxl,hyl] at e <;> omega

/-- The old-code first coordinate field follows from the new-code
existence field by injective source renaming and internal uniqueness. -/
theorem firstXFromFirstY
    (firstY : Derives false (.imp (value leadY 13)
      (.ex0 10 (pairFormula (v 13) (v 10) (v 2))))) :
    Derives false (.imp oldPair (.imp (value leadX 14) (.eq (v 14) (v 6)))) := by
  have move : Derives false (.imp (value leadX 14)
      (.ex0 10 (pairFormula (v 14) (v 10) (v 1)))) :=
    L2Logic.RCA0.Rename.derives (swapShift 13) (swapShiftInject 13 (by decide)) firstY
  change D [] _
  apply introImp
  apply introImp
  let Δ := [oldPair,value leadX 14]
  have h : D Δ (.ex0 10 (pairFormula (v 14) (v 10) (v 1))) :=
    mp (lift move) (hyp (by simp [Δ]))
  apply ex0Elim h _ _ (by decide)
  · have a : D (Δ++[pairFormula (v 14) (v 10) (v 1)]) oldPair := hyp (by simp [Δ])
    have b : D (Δ++[pairFormula (v 14) (v 10) (v 1)]) (pairFormula (v 14) (v 10) (v 1)) := hyp (by simp)
    exact eqSymm (left (pairUnique a b))
  · intro p hp
    simp [Δ] at hp
    rcases hp with rfl|rfl <;> decide

/-- The exact new-code second-coordinate existence formula. -/
def SecondYReads : Prop :=
  Derives false (.imp (value lastY 16)
    (.ex0 10 (pairFormula (v 10) (v 16) (v 2))))

/-- The old-code second coordinate field uses the same structural
transport and the exact original polynomial decoding uniqueness. -/
theorem secondXFromSecondY (secondY : SecondYReads) :
    Derives false (.imp oldPair (.imp (value lastX 17) (.eq (v 17) (v 7)))) := by
  have move : Derives false (.imp (value lastX 17)
      (.ex0 10 (pairFormula (v 10) (v 17) (v 1)))) :=
    L2Logic.RCA0.Rename.derives (swapShift 16) (swapShiftInject 16 (by decide)) secondY
  change D [] _
  apply introImp
  apply introImp
  let Δ := [oldPair,value lastX 17]
  have h : D Δ (.ex0 10 (pairFormula (v 10) (v 17) (v 1))) :=
    mp (lift move) (hyp (by simp [Δ]))
  apply ex0Elim h _ _ (by decide)
  · have a : D (Δ++[pairFormula (v 10) (v 17) (v 1)]) oldPair := hyp (by simp [Δ])
    have b : D (Δ++[pairFormula (v 10) (v 17) (v 1)]) (pairFormula (v 10) (v 17) (v 1)) := hyp (by simp)
    exact eqSymm (right (pairUnique a b))
  · intro p hp
    simp [Δ] at hp
    rcases hp with rfl|rfl <;> decide

/-- Three independent residual literal graph theorems suffice. This
record is a scope of unfinished proof work, not a claimed witness. -/
structure RemainingPairReads : Prop where
  firstY : Derives false (.imp (value leadY 13)
    (.ex0 10 (pairFormula (v 13) (v 10) (v 2))))
  secondY : SecondYReads
  tie : Derives false (.imp oldPair (.imp (returns (distance leadY leadX) 14 .zero)
    (.imp (value lastY 16) (pairFormula (v 6) (v 16) (v 2)))))

theorem RemainingPairReads.complete (h : RemainingPairReads) : PairReads :=
  ⟨h.firstY,firstXFromFirstY h.firstY,secondXFromSecondY h.secondY,
    h.tie,actualContinuation⟩

#print axioms firstXFromFirstY
#print axioms secondXFromSecondY
#print axioms RemainingPairReads.complete
#print axioms actualContinuation
end Ground.Tuple.Edge
