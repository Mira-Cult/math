import OrdinalAnalysisAdaptersAggregate436.Generation
import OrderGradedFormation
import OrderTraversal

/-! Grade certificate for the exact already-published semantic aggregate
synthesis and ordinary wrapper term. No alternative enumeration or
proof search is used. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace NativeLongAsk.OrderSemantic
open NativeLongAsk OrdinalAnalysis OrderPotential OrderFormation OrderGradedTyping

theorem collectPoint {n : Nat} {D : Fin n → Type} {xs : (i : Fin n) → Option (D i)}
    {out : (i : Fin n) → D i} (h : Aggregate.collect xs=some out) : ∀ i, xs i=some (out i) := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    rw [Aggregate.collect] at h
    cases h0 : xs 0 <;> rw [h0] at h
    · simp at h
    case some v =>
      cases ht : Aggregate.collect (fun i : Fin n=>xs i.succ) <;> rw [ht] at h
      · simp at h
      case some tail =>
        simp at h
        subst out
        intro i; refine Fin.cases h0 (fun j => ?_) i
        exact ih ht j

theorem foldClosed {A : Type} (join : A→A→A) (P : A→Prop)
    (hj : ∀ a b, P a → P b → P (join a b)) (xs : List (Option A))
    (hxs : ∀ a, some a ∈ xs → P a) {v : A} (h : Aggregate.fold join xs=some v) : P v := by
  induction xs generalizing v with
  | nil => simp [Aggregate.fold] at h
  | cons x xs ih =>
    rw [Aggregate.fold] at h
    cases x with
    | none => exact ih (fun a ha=>hxs a (by simp [ha])) h
    | some a =>
      cases e : Aggregate.fold join xs with
      | none =>
        rw [e] at h
        change some a=some v at h
        cases h; exact hxs _ (by simp)
      | some b =>
        rw [e,Aggregate.merge] at h
        cases h
        exact hj _ _ (hxs _ (by simp)) (ih (fun a ha=>hxs a (by simp [ha])) e)

theorem synthGraded {g b d : Nat} {s : Signature} {p : SemanticPotential g s}
    (h : (semanticAlgebra g).synth b d s=some p) :
    GTyped g s.kinds (targetContext s) p.term (potential s.result) := by
  induction d generalizing s with
  | zero => simp [Aggregate.Algebra.synth] at h
  | succ d ih =>
    rw [Aggregate.Algebra.synth] at h
    apply foldClosed _ (fun p : SemanticPotential g s =>
      GTyped g s.kinds (targetContext s) p.term (potential s.result)) _ _ _ h
    · intro a b ha hb
      exact joinAtGTyped a.admitted ha hb
    · intro a ha
      obtain ⟨r,_,e⟩ := List.mem_map.mp ha
      unfold Aggregate.Algebra.candidate at e
      cases c : Aggregate.collect (fun i : Fin ((formation g).arity r) =>
        (semanticAlgebra g).synth b d ((formation g).premise r i)) with
      | none => simp [c] at e
      | some kids =>
        simp [c] at e
        subst a
        exact assemblePotentialGTyped r (fun i=>(kids i).term) (fun i=>ih (collectPoint c i))

theorem numLiftG {g : Nat} {Δ : List Kind} {Γ : List Ty} {t : Term}
    (h : GTyped g Δ Γ t CN) : GTyped g Δ Γ (numLift t) (potential CN) := by
  have ht := h.tyRen (Γk:=.star::Δ) (·+1) (fun i k hi=>hi)
  have ht' : GTyped g (.star::Δ) (dict .star (.var 0)::Γ.map (fun a=>a.ren (·+1)))
      ((t.tyRen (·+1)).ren (·+1)) CN := ht.ren (·+1) (fun i A hi=>hi)
  exact .gen (allowedStar _) (.lam (dictGraded (.var rfl (allowedStar _))) (.spec ht' (.var rfl (allowedStar _))))

theorem sumPotentialG (g : Nat) : GTyped g [.star] primitiveContext sumPotential (potential (.arr (.arr CN I) I)) := by
  have ki : Graded g [.star] I .star := .var rfl (allowedStar _)
  have kn := cnGraded g [.star]
  have kp := potentialGraded kn
  exact .lam (.arr kp ki) (.app (.var rfl (.arr (.arr kn ki) ki))
    (.lam kn (.app (.var rfl (.arr kp ki)) (numLiftG (.var rfl kn)))))

theorem ordinaryWrapG {g : Nat} {t : Term} (h : GTyped g [.star] (targetContext root) t I) :
    GTyped g [.star] primitiveContext (ordinaryWrap t) I := by
  have h' : GTyped g [.star] (targetContext root ++ primitiveContext) t I := by
    have q := h.ren (Γ':=targetContext root ++ primitiveContext) id
      (by intro i A hi
          have hlt := (List.getElem?_eq_some_iff.mp hi).choose
          simpa [List.getElem?_append_left hlt] using hi)
    simpa only [termRenId] using q
  have kI : Graded g [.star] I .star := .var rfl (allowedStar _)
  have kB : Graded g [.star] binaryI .star := .arr kI (.arr kI kI)
  have kU : Graded g [.star] unaryI .star := .arr kI kI
  have kS : Graded g [.star] sumI .star := potentialGraded (.arr (.arr (cnGraded _ _) kI) kI)
  exact .app (.app (.app (.app (.app (.app (.app
    (.lam kB (.lam kS (.lam kU (.lam kB (.lam kB (.lam kI (.lam kI h')))))))
    (.var rfl kB)) (sumPotentialG _)) (.var rfl kU)) (.var rfl kB)) (.var rfl kB)) (.var rfl kI)) (.var rfl kI)

theorem ordinaryStageG {g b : Nat} {t : Term} (h : ordinarySemanticStage g b=some t) :
    GTyped g [.star] primitiveContext t I := by
  unfold ordinarySemanticStage semanticStageTerm at h
  cases e : (semanticAlgebra g).synth b b root with
  | none => simp [e] at h
  | some p => simp [e] at h; subst t; exact ordinaryWrapG (synthGraded e)

theorem stageTraversalG {g b : Nat} {t : Term} (h : ordinarySemanticStage g b=some t) :
    GTyped g [] [] (OrderTraversal.traversal t) CN := OrderTraversal.traversalG (ordinaryStageG h)

#print axioms synthGraded
#print axioms ordinaryStageG
#print axioms stageTraversalG
end NativeLongAsk.OrderSemantic
