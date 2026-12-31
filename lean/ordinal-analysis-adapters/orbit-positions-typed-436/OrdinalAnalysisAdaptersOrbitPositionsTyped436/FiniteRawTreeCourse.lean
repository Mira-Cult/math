import OrdinalAnalysisAdaptersOrbitPositionsTyped436.PartialRawCourse
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.FiniteRawTreeCompiler
set_option autoImplicit false
namespace NativeLongAsk.IterativeCollapseTerms
open OrderPotential OrderFormation OrderGradedTyping IterativeCollapseTypes
open NativeLongAsk.ParametricPR.Typed
open NativeLazyReceipt NativeQuery.NativeSelectedSemantics
variable {g : Nat} {Δ : List Kind} {Γ : List Ty}

def finiteRawStep (u : Tm g Δ Γ U) (cmp : Tm g Δ Γ CTy) :
    Tm g Δ Γ (arrows [CN,.arr CN L] L) :=
  Tm.lam (cnGraded _ _) (Tm.lam (.arr (cnGraded _ _) (LG _ _))
    (rawTreeEntry (weakenPrefix u [.arr CN L,CN]) (weakenPrefix cmp [.arr CN L,CN])
      (Tm.var 1 rfl (cnGraded _ _)) (Tm.var 0 rfl (.arr (cnGraded _ _) (LG _ _)))))

/-- Same finite raw-entry recurrence as finiteRawTree, with the common
verified course-of-values combinator. This implementation retains a
curried row template rather than inlining its body into the update. -/
def finiteRawTreeCourse (u : Tm g Δ Γ U) (cmp : Tm g Δ Γ CTy) (n : Tm g Δ Γ CN) : Tm g Δ Γ L :=
  courseAt lZero (finiteRawStep u cmp) n (LG _ _)

theorem finiteRawTreeCourseRep {X : Type} {R : X→Term→Prop} {valid : Nat→Prop} {f : Nat→X}
    (u : Tm g Δ Γ U) (cmp : Tm g Δ Γ CTy) (n : Tm g Δ Γ CN)
    (k : Nat) (hk : valid k) (hn : NumRep k n.term)
    (hstep : ∀ i c tab, valid i→NumRep i c→PartialLookupRep R valid f i tab→
      AnswerRep R (f i) (.app (.app (finiteRawStep u cmp).term c) tab)) :
    AnswerRep R (f k) (finiteRawTreeCourse u cmp n).term :=
  courseAtAdmissibleRep lZero (finiteRawStep u cmp) n (LG _ _) k hn hk hstep

#print axioms finiteRawTreeCourse
#print axioms finiteRawTreeCourseRep
end NativeLongAsk.IterativeCollapseTerms
