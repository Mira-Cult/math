import OrdinalAnalysisAdaptersAggregate436.OpenAggregateFunctor
import OrdinalAnalysisAdaptersAggregate436.PureFormationTree

/-! Every actual closed synthesized aggregate stage embeds into some
open stage at the empty input. The proof reuses the original full
graded typing and actual contextual evaluator; it does not identify
the two different diagonal budgets or presume their terms equal. -/
set_option autoImplicit false
namespace NativeLongAsk.OrderSemantic.OpenAggregate
open NativeLongAsk OrdinalAnalysis OrderPotential OrderFormation OrderGradedTyping

def skipSuffix (n i : Nat) : Nat := if i<n then i else i+1

theorem appendLookup {A : Type} (xs : List A) (a : A) (i : Nat) :
    (xs++[a])[skipSuffix xs.length i]?=xs[i]? := by
  by_cases h : i<xs.length
  · simp [skipSuffix,h,List.getElem?_append_left h]
  · have h₀ : xs[i]?=none := List.getElem?_eq_none (by omega)
    have h₁ : (xs++[a])[i+1]?=none := List.getElem?_eq_none (by simp;omega)
    simp [skipSuffix,h]

theorem appendEnvMatch (xs : List Value) (v : Value) :
    EnvMatch (skipSuffix xs.length) xs (xs++[v]) :=
  ⟨fun i=>by rw [appendLookup],fun i a h=>⟨a,by rw [appendLookup,h],.refl _⟩⟩

theorem primitiveContextTypes (g : Nat) :
    ContextTypes g [.star] primitiveContext := by
  intro i a h
  have hi : i<6 := (List.getElem?_eq_some_iff.mp h).choose
  have hs : i=0∨i=1∨i=2∨i=3∨i=4∨i=5 := by omega
  have hI : Graded g [.star] I .star := .var rfl (allowedStar _)
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp [primitiveContext] at h; subst a
  all_goals first | exact hI | exact .arr hI (.arr hI hI) | exact .arr hI hI |
    exact .arr (.arr (cnGraded g [.star]) hI) hI

theorem openContextTypes (g : Nat) : ContextTypes g [.star] (primitiveContext++[I]) := by
  intro i a h
  by_cases hi : i<primitiveContext.length
  · apply primitiveContextTypes g i a
    simpa [List.getElem?_append_left hi] using h
  · have hs : i=primitiveContext.length := by
      have hlt := (List.getElem?_eq_some_iff.mp h).choose
      simp at hlt
      omega
    subst i
    simp at h
    subst a
    exact .var rfl (allowedStar _)

theorem rootKindsOK (g : Nat) : ContextOK g [.star] := by
  intro i k h
  cases i with
  | zero=>simp at h;subst k;exact allowedStar _
  | succ i=>simp at h

theorem sourceRenamed {g b : Nat} {p : SemanticPotential g root}
    (h : (semanticAlgebra g).synth b b root=some p) :
    ∃ tree : Aggregate.Tree (formation g) openRoot,∃ v,
      Eval ((semanticAlgebra g).evaluateTree tree).term (primitiveEnv++[.zero]) v ∧
      Meaning v (potentialOrder p) := by
  obtain ⟨ht,he,hm⟩:=ordinarySemanticStageMeaning h
  let r := skipSuffix primitiveContext.length
  have hg := (ordinaryStageG ht).ren (Γ':=primitiveContext++[I]) r (by intro i a hi;rw [appendLookup];exact hi)
  have hp := pureRen (ordinaryWrapPure p.pure) r
  obtain ⟨tree,htree⟩ := pureGradedTree hg hp (rootKindsOK g) (openContextTypes g)
  have hr : EnvMatch r primitiveEnv (primitiveEnv++[.zero]) := appendEnvMatch primitiveEnv .zero
  obtain ⟨v,hv,hrel⟩ := Run.forward he (.eval (TermMatch.ren _ r) hr)
  refine ⟨tree,v,?_,hm.forward hrel⟩
  change Eval (treeTerm tree) _ _
  rw [htree]
  exact hv

theorem relatedAppend {C D : List Species} {v p w q : List Value}
    (h : RelatedContext C v p) (h' : RelatedContext D w q) :
    RelatedContext (C++D) (v++w) (p++q) := by
  induction h with
  | nil=>exact h'
  | cons hr _ ih=>exact .cons hr ih

theorem closedStageIntoOpen {g b : Nat} {p : SemanticPotential g root}
    (h : (semanticAlgebra g).synth b b root=some p) :
    ∃ c,Nonempty (RelationalEmbedding (potentialOrder p) ((stageFunctor.{0} g c).obj (RelationalOrder.finite 0))) := by
  obtain ⟨tree,v,hv,hm⟩ := sourceRenamed h
  obtain ⟨c,q,hq,hmajor⟩:=everyFormationMajorized tree
  let ctx:=rootSpecies++[Isem]
  have hc : ContextDenote rootTypes openRoot.context ctx :=
    zipAppend rootContextDenote (.cons rootI .nil)
  have hr : RelatedContext ctx (primitiveEnv++[.zero]) (rootPotentialEnv++[.zero]) :=
    relatedAppend rootRelated (.cons (Irefl ⟨_,.zero⟩) .nil)
  obtain ⟨a,w,ha,hw,hrel⟩:=hmajor rootTypes ctx (primitiveEnv++[.zero]) (rootPotentialEnv++[.zero]) (.plus::primitiveEnv) Isem
    rfl hc rootI hr (rootRealized primitiveEnv)
  obtain ⟨a',w',A,ha',hm',hw',hs,he⟩:=openPotentialShapeExact q
  have ea:=Run.unique ha hv
  have ew:=Run.unique hw ha'
  rw [ea,ew] at hrel
  obtain ⟨e⟩:=groundRelExact hrel hm hm'
  have eq : (stageFunctor.{0} g c).obj (RelationalOrder.finite 0)=A := by
    unfold stageFunctor stageShape
    rw [hq]
    exact ((openPotentialShape q).objExact _).trans he
  exact ⟨c,⟨eq.symm ▸ e⟩⟩

#print axioms sourceRenamed
#print axioms closedStageIntoOpen
end NativeLongAsk.OrderSemantic.OpenAggregate
