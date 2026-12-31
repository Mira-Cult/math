import L2Logic.CodedGraphs
import PALogic.DerivationBuilders

/-! Exact connection between the ordinary L2 arithmetic comprehension
schema and the closure used by the real-coded model semantics. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.CodedOmega
open L2Logic.L2 PALogic.Spec.PA

theorem holdsSetCongr (R : Real) (p : L2.Form) : ∀ (a b c : Assignment),
    (∀ X∈p.freeSetVars, lookup b X=lookup c X) → (holds R a b p ↔ holds R a c p) := by
  induction p with
  | eq t u => intros; rfl
  | lt t u => intros; rfl
  | mem t X =>
    intro a b c h
    change member R (lookup b X) (t.eval (lookup a)) ↔ member R (lookup c X) (t.eval (lookup a))
    rw [h X (by simp [L2.Form.freeSetVars])]
  | imp p q ih jh =>
    intro a b c h
    simp only [L2.Form.freeSetVars,List.mem_append] at h
    change (holds R a b p → holds R a b q) ↔ _
    rw [show holds R a b p ↔ holds R a c p from ih a b c (fun X hx=>h X (.inl hx)),
        show holds R a b q ↔ holds R a c q from jh a b c (fun X hx=>h X (.inr hx))]
    rfl
  | neg p ih =>
    intro a b c h
    change (¬holds R a b p) ↔ ¬holds R a c p
    rw [ih a b c h]
  | all0 x p ih =>
    intro a b c h
    exact forall_congr' fun v => ih ((x,v)::a) b c h
  | all1 X p ih =>
    intro a b c h
    change (∀ i, holds R a ((X,i)::b) p) ↔ (∀ i, holds R a ((X,i)::c) p)
    apply forall_congr' fun i => ih _ _ _ ?_
    intro Y hy
    by_cases e : Y=X
    · simp [lookup,e]
    · simp only [lookup,e,ite_false]
      apply h Y
      simp [L2.Form.freeSetVars,List.mem_filter,hy,e]

theorem holdsSetFresh (R : Real) (p : L2.Form) (a b : Assignment) (X i : Nat)
    (h : X∉p.freeSetVars) : holds R a ((X,i)::b) p ↔ holds R a b p := by
  apply holdsSetCongr
  intro Y hy
  have ne : Y≠X := by intro e; exact h (e ▸ hy)
  simp [lookup,ne]

theorem holdsIff (R : Real) (a b : Assignment) (p q : L2.Form) :
    holds R a b (.iff p q) ↔ (holds R a b p ↔ holds R a b q) := by
  rw [L2.Form.iff,holdsAnd]
  change ((holds R a b p → holds R a b q) ∧ (holds R a b q → holds R a b p)) ↔ _
  exact ⟨fun ⟨h,g⟩=>⟨h,g⟩,fun e=>⟨e.mp,e.mpr⟩⟩

def arithCA (x X : Nat) (p : L2.Form) : L2.Form :=
  .ex1 X (.all0 x (.iff (.mem (.var x) X) p))

theorem comprehensionAxExact {R S : Real} (h : Compositional R S)
    (p : L2.Form) (a b : Assignment) (x X : Nat) (fresh : X∉p.freeSetVars) :
    Sat S a b (arithCA x X p) ↔ ∃ i, ∀ n,
      member R i n ↔ Sat S ((x,n)::a) b p := by
  rw [adequacy h,arithCA,holdsEx1]
  change (∃ i, ∀ n, holds R ((x,n)::a) ((X,i)::b) (.iff (.mem (.var x) X) p)) ↔ _
  simp only [holdsIff,holds,Term.eval,lookup,ite_true,holdsSetFresh R p _ b X _ fresh,adequacy h]

def ModelArithmeticComprehension (S : Real) : Prop :=
  ∀ p : L2.Form, IsArith p → ∀ a b x X, X∉p.freeSetVars →
    Sat S a b (arithCA x X p)

theorem modelComprehension_iff {R S : Real} (h : Compositional R S) :
    ModelArithmeticComprehension S ↔ Comprehension S R := by
  constructor
  · intro ax p hp a b x
    let X := PALogic.PAControls.freshVar p.freeSetVars
    have fresh : X∉p.freeSetVars := PALogic.PAControls.freshVar_not_mem _
    exact (comprehensionAxExact h p a b x X fresh).mp (ax p hp a b x X fresh)
  · intro comp p hp a b x X fresh
    exact (comprehensionAxExact h p a b x X fresh).mpr (comp p hp a b x)

#print axioms holdsSetCongr
#print axioms comprehensionAxExact
#print axioms modelComprehension_iff
end L2Logic.CodedOmega
