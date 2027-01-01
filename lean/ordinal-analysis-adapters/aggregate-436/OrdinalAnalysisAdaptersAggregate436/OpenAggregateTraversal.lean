import OrdinalAnalysisAdaptersAggregate436.OpenAggregateLower
import OrdinalAnalysisAdaptersAggregate436.GradedStage

/-! Same-grade typed traversal of the exact all-input aggregate.
The additional terminal tag 6 is the supplied order parameter, not
an evaluation oracle. All other traversal primitives are unchanged. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace NativeLongAsk.OrderSemantic.OpenAggregate
open NativeLongAsk OrdinalAnalysis OrderPotential OrderFormation OrderGradedTyping

def ordinaryWrapOpen (t : Term) : Term :=
  .app (.app (.app (.app (.app (.app (.app (.app
    (.lam binaryI (.lam I (.lam sumI (.lam unaryI (.lam binaryI (.lam binaryI (.lam I (.lam I t))))))))
    (.var 2)) (.var 6)) sumPotential) (.var 4)) (.var 3)) (.var 2)) (.var 1)) (.var 0)

theorem ordinaryWrapOpenG {g : Nat} {t : Term} (h : GTyped g [.star] (targetContext openRoot) t I) :
    GTyped g [.star] (primitiveContext++[I]) (ordinaryWrapOpen t) I := by
  have h' : GTyped g [.star] (targetContext openRoot ++ (primitiveContext++[I])) t I := by
    have q := h.ren (Γ':=targetContext openRoot ++ (primitiveContext++[I])) id
      (by intro i A hi
          have hlt := (List.getElem?_eq_some_iff.mp hi).choose
          simpa [List.getElem?_append_left hlt] using hi)
    simpa only [termRenId] using q
  have kI : Graded g [.star] I .star := .var rfl (allowedStar _)
  have kB : Graded g [.star] binaryI .star := .arr kI (.arr kI kI)
  have kU : Graded g [.star] unaryI .star := .arr kI kI
  have kS : Graded g [.star] sumI .star := potentialGraded (.arr (.arr (cnGraded _ _) kI) kI)
  have hs := (sumPotentialG g).ren (Γ':=primitiveContext++[I]) id (by
    intro i A hi
    have hlt := (List.getElem?_eq_some_iff.mp hi).choose
    simpa [List.getElem?_append_left hlt] using hi)
  have hs' : GTyped g [.star] (primitiveContext++[I]) sumPotential sumI := by
    simpa only [termRenId,sumI] using hs
  exact .app (.app (.app (.app (.app (.app (.app (.app
    (.lam kB (.lam kI (.lam kS (.lam kU (.lam kB (.lam kB (.lam kI (.lam kI h'))))))))
    (.var rfl kB)) (.var rfl kI)) hs') (.var rfl kU)) (.var rfl kB)) (.var rfl kB)) (.var rfl kI)) (.var rfl kI)

theorem ordinaryWrapOpenPure {t : Term} (h : Pure t) : Pure (ordinaryWrapOpen t) :=
  .app (.app (.app (.app (.app (.app (.app (.app
    (.lam (.lam (.lam (.lam (.lam (.lam (.lam (.lam h))))))))
    (.var _)) (.var _)) sumPotentialPure) (.var _)) (.var _)) (.var _)) (.var _)) (.var _)

def traversalPrimitive (i : Nat) : Term :=
  if i=6 then OrderTraversal.leaf 6 else OrderTraversal.primitive i

theorem traversalPrimitiveG (g : Nat) (i : Nat) (A : Ty)
    (h : (OrderTraversal.primitiveType++[OrderTraversal.R])[i]?=some A) :
    GTyped g [] [] (traversalPrimitive i) A := by
  by_cases hi : i<6
  · have h' : OrderTraversal.primitiveType[i]?=some A := by
      have hel : i<OrderTraversal.primitiveType.length := hi
      simpa [List.getElem?_append_left hel] using h
    simp only [traversalPrimitive,show i≠6 from by omega,ite_false]
    exact OrderTraversal.primitiveG _ _ _ _ h'
  · have hlt := (List.getElem?_eq_some_iff.mp h).choose
    change i<7 at hlt
    have he : i=6 := by omega
    subst i
    simp [OrderTraversal.primitiveType] at h
    subst A
    exact OrderTraversal.leafG _ _ _ _

def closeOpenOrder (t : Term) : Term :=
  (t.tySub (fun _=>OrderTraversal.R)).sub traversalPrimitive

def openTraversal (t : Term) : Term := .app (closeOpenOrder t) (NativeLongAsk.numeral 0)

theorem closeOpenOrderG {g : Nat} {t : Term} (h : GTyped g [.star] (primitiveContext++[I]) t I) :
    GTyped g [] [] (closeOpenOrder t) OrderTraversal.R := by
  have h' := h.tySub (Γk:=[]) (fun _=>OrderTraversal.R) (by
    intro i k hi
    cases i with
    | zero=>change some .star=some k at hi;cases hi;exact OrderTraversal.rGraded _ _
    | succ i=>simp at hi)
  change GTyped g [] (OrderTraversal.primitiveType++[OrderTraversal.R]) _ OrderTraversal.R at h'
  exact h'.sub traversalPrimitive (traversalPrimitiveG g)

theorem openTraversalG {g : Nat} {t : Term} (h : GTyped g [.star] (primitiveContext++[I]) t I) :
    GTyped g [] [] (openTraversal t) CN := .app (closeOpenOrderG h) (OrderTraversal.numeralG _ _ _ _)

def openStageTraversal (g b : Nat) : Option Term :=
  (openStageTerm g b).map (fun t=>openTraversal (ordinaryWrapOpen t))

theorem openStageTraversalG {g b : Nat} {t : Term} (h : openStageTraversal g b=some t) :
    GTyped g [] [] t CN := by
  unfold openStageTraversal openStageTerm at h
  cases he : (semanticAlgebra g).synth b b openRoot with
  | none=>simp [he] at h
  | some p=>simp [he] at h;subst t;exact openTraversalG (ordinaryWrapOpenG (synthGraded he))

#print axioms ordinaryWrapOpenG
#print axioms openStageTraversalG
end NativeLongAsk.OrderSemantic.OpenAggregate
