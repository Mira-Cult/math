import ParameterFreeReaders.BuchholzIDHistoryContext

namespace ParameterFreeReaders.Buchholz.ID

/-- Suspension means that the chosen origin has no following supplied
point. The particular universal body and ordinary premise function
are preserved for resumption. -/
def Suspended (r : Nat) (xs : List Nat) (e : Exposure) : Prop :=
  ∃ x A p,e=.ordinary (.all A) p ∧ x∈xs ∧
    A=.disj (.arith r [.var 0,.num x] false) (.row 0 (.var 0) true) ∧
      xs[xs.idxOf x+1]?=none

theorem idxOfGet {xs : List Nat} {x : Nat} (h : x∈xs) : xs[xs.idxOf x]?=some x := by
  have hl := List.idxOf_lt_length_of_mem h
  rw [List.getElem?_eq_getElem hl,List.getElem_idxOf hl]

/-- The fixed plan either selects an actual marked numerical child
or suspends at the correct marked universal. No axiom, unavailable
child or high inference can be a terminal state. -/
theorem historyPlanCorrect (B : Bank) (truth : Nat → List Nat → Bool) (r : Nat)
    (hB : B.operator 0=accessibilityOperator r) (xs : List Nat)
    (hpath : HistoryValid truth r xs) (Γ : Sequent) (e : Exposure)
    (hg : e.good B truth Γ) (hm : MarkedSequent truth r xs Γ)
    (hc : e.complete) (hd : e.degree=0) (hh : e.noHighAt 0) :
    match historyPlan truth xs e with
    | none => Suspended r xs e
    | some n => ∃ q,choiceAtHead n q e.head ∧ MarkedSequent truth r xs (q.sequent B) := by
  cases e with
  | ax Δ => exact False.elim (Marked.noAx (hm.sub hg.2) hg.1)
  | high i a s E p => exact False.elim (Nat.not_lt_zero i hh)
  | rep q => exact ⟨q,⟨rfl,rfl⟩,hm.sub hg.2.2⟩
  | ordinary rule p =>
    have hpri := hm.sub hg.2.1
    have follow (n : Nat) (hn : rule.accepts n)
        (hmin : MarkedSequent truth r xs (rule.minor B n)) :
        ∃ q,choiceAtHead n q (Exposure.ordinary rule p).head ∧ MarkedSequent truth r xs (q.sequent B) := by
      obtain ⟨q,hq⟩ := hc n hn
      exact ⟨q,hq,(hm.append hmin).sub (hg.2.2 n q hq).2.2⟩
    cases rule with
    | conj A D =>
      have h : Marked truth r xs (.conj A D) := hpri _ (by simp [OrdinaryRule.principal])
      cases h
    | ex A t =>
      have h : Marked truth r xs (.ex A) := hpri _ (by simp [OrdinaryRule.principal])
      cases h
    | disj A D b =>
      have h : Marked truth r xs (.disj A D) := hpri _ (by simp [OrdinaryRule.principal])
      exact follow 0 rfl (MarkedSequent.single (h.disjMinor hpath b))
    | closure i t =>
      have h : Marked truth r xs (.row i t true) := hpri _ (by simp [OrdinaryRule.principal])
      obtain ⟨rfl,_,x,hx,rfl⟩ := h.row
      apply follow 0 rfl
      rw [OrdinaryRule.minor,hB,accessibilityAt]
      exact MarkedSequent.single (.universal x hx)
    | all A =>
      have h : Marked truth r xs (.all A) := hpri _ (by simp [OrdinaryRule.principal])
      obtain ⟨x,hx,rfl⟩ := h.univ
      simp only [historyPlan,decodeUniversal]
      cases hy : xs[xs.idxOf x+1]? with
      | none => exact ⟨x,_,p,rfl,hx,rfl,hy⟩
      | some y =>
        apply follow y trivial
        exact MarkedSequent.single (.clause (xs.idxOf x) x y (idxOfGet hx) hy)
    | cut C =>
      have hc' : C.arithmeticLiteral := by
        rcases hg.1.1 with h|h
        · cases C with
          | row i t b => cases b <;> simp_all [Formula.complexCut,Exposure.degree,Exposure.complex,OrdinaryRule.complex]
          | _ => simp_all [Formula.complexCut,Exposure.degree,Exposure.complex,OrdinaryRule.complex]
        · exact h
      cases C with
      | arith s args b =>
        simp only [historyPlan]
        by_cases he : truth s (args.map (NTerm.eval (fun _=>0)))=b
        · simp only [he,↓reduceIte]
          apply follow 1 (by exact (by decide : 1<2))
          apply MarkedSequent.single
          cases b <;> exact .literal _ _ _ (by simp [he])
        · simp only [he,↓reduceIte]
          exact follow 0 (by exact (by decide : 0<2)) (MarkedSequent.single (.literal _ _ _ he))
      | _ => cases hc'

#print axioms historyPlanCorrect

end ParameterFreeReaders.Buchholz.ID
