import OrdinalAnalysisAdaptersBuchholzPi11Proof436.HistoryMapReady
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 400000
set_option maxRecDepth 2048
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open Aperture.Bridge
open _root_.ParameterFreeReaders.Buchholz.ID
namespace PRAReady
variable {history : PR 2} {op : PR 3} {B C : Bank} {truth : Nat→List Nat→Bool}

theorem mapOpenAxiomSymbol (sym : Nat) (he : sym=eqSymbol) (hEq : ∀ x y,truth sym [x,y]=true ↔ x=y)
    (φ : Nat→Formula) {Γ : Sequent} (h : OpenAxValid truth Γ) (hr : ClauseProof history op Γ) :
    PRAReady history op (ParameterFreeReaders.Buchholz.ID.mapOpenAxiom (B:=C) sym hEq φ h) := by
  subst sym
  exact PRAReady.mapOpenAxiom hEq φ h hr

theorem mapRows (M : SourceRowMap B C truth) (heq:M.eqSymbol=eqSymbol)
    (hC:∀ i t hi,PRAReady history op (M.closure i t hi))
    (hL:∀ i F t hi q,M.least i F t hi=some q→PRAReady history op q)
    {Γ : Sequent} (d : StandardProof B truth Γ) (hd:PRAReady history op d)
    (q : StandardProof C truth (Γ.map (Formula.mapRows M.φ))) (hq:d.mapRows M=some q) :
    PRAReady history op q := by
  induction d with
  | identity A=>
    simp only [StandardProof.mapRows.eq_1,Option.some.injEq] at hq
    subst q
    strip_ready_cast
    all_goals first | (simp [Formula.mapRowsNeg]) | apply PRAReady.identity
  | arithmetic s xs b h=>
    rw [StandardProof.mapRows.eq_2] at hq
    cases hq
    exact hd
  | arithmeticClause Γ hall h=>
    simp only [StandardProof.mapRows.eq_3,Option.some.injEq] at hq
    subst q
    strip_ready_cast
    all_goals first
      | (symm; calc
          _ = Γ.map id := by apply List.map_congr_left; intro a ha; have hh:=hall a ha; cases a <;> simp_all [Formula.arithmeticLiteral,Formula.mapRows]
          _ = Γ := List.map_id _)
      | (apply PRAReady.atomic; exact hd _ (by simp [StandardProof.atomicRoster]))
  | openAxiom Γ hall h=>
    simp only [StandardProof.mapRows.eq_4,Option.some.injEq] at hq
    subst q
    exact mapOpenAxiomSymbol M.eqSymbol heq M.eqParity M.φ h (hd _ (by simp [StandardProof.atomicRoster]))
  | weaken h d ih=>
    cases e:d.mapRows M with
    | none=>rw [StandardProof.mapRows.eq_5,e] at hq; cases hq
    | some r=>
      rw [StandardProof.mapRows.eq_5,e] at hq
      cases hq;apply PRAReady.weaken;exact ih hd r e
  | conj Γ A D d₁ d₂ ih₁ ih₂=>
    cases e₁:d₁.mapRows M with
    | none=>rw [StandardProof.mapRows.eq_6,e₁] at hq; cases hq
    | some r₁=>
      cases e₂:d₂.mapRows M with
      | none=>rw [StandardProof.mapRows.eq_6,e₁,e₂] at hq; cases hq
      | some r₂=>
        rw [StandardProof.mapRows.eq_6,e₁,e₂] at hq
        cases hq
        apply PRAReady.conj
        · exact ih₁ (fun a ha=>hd a (List.mem_append.mpr (Or.inl ha))) r₁ e₁
        · exact ih₂ (fun a ha=>hd a (List.mem_append.mpr (Or.inr ha))) r₂ e₂
  | disj Γ A D right d ih=>
    cases e:d.mapRows M with
    | none=>rw [StandardProof.mapRows.eq_7,e] at hq; cases hq
    | some r=>
      rw [StandardProof.mapRows.eq_7,e] at hq
      cases hq
      apply PRAReady.disj
      cases right <;> exact ih hd r e
  | all Γ A d ih=>
    cases e:d.mapRows M with
    | none=>rw [StandardProof.mapRows.eq_8,e] at hq; cases hq
    | some r=>
      rw [StandardProof.mapRows.eq_8,e] at hq
      cases hq
      apply PRAReady.all
      repeat' first | strip_ready_cast | exact ih hd r e | rfl | rw [MapRowsContextRename M.φ M.unary] | rw [Formula.mapRowsAt M.φ M.unary]
  | ex Γ A t d ih=>
    cases e:d.mapRows M with
    | none=>rw [StandardProof.mapRows.eq_9,e] at hq; cases hq
    | some r=>
      rw [StandardProof.mapRows.eq_9,e] at hq
      cases hq
      apply PRAReady.ex
      repeat' first | strip_ready_cast | exact ih hd r e | rfl | rw [MapRowsContextRename M.φ M.unary] | rw [Formula.mapRowsAt M.φ M.unary]
  | cut Γ A d₁ d₂ ih₁ ih₂=>
    cases e₁:d₁.mapRows M with
    | none=>rw [StandardProof.mapRows.eq_10,e₁] at hq; cases hq
    | some r₁=>
      cases e₂:d₂.mapRows M with
      | none=>rw [StandardProof.mapRows.eq_10,e₁,e₂] at hq; cases hq
      | some r₂=>
        rw [StandardProof.mapRows.eq_10,e₁,e₂] at hq
        cases hq
        apply PRAReady.cut
        · exact ih₁ (fun a ha=>hd a (List.mem_append.mpr (Or.inl ha))) r₁ e₁
        · repeat' first | strip_ready_cast | exact ih₂ (fun a ha=>hd a (List.mem_append.mpr (Or.inr ha))) r₂ e₂ | rfl | simp only [Formula.at,Formula.neg_subst,Formula.mapRowsNeg,List.map_cons,List.map_nil]
  | closure Γ i t hi d ih=>
    cases e:d.mapRows M with
    | none=>rw [StandardProof.mapRows.eq_11,e] at hq; cases hq
    | some r=>
      rw [StandardProof.mapRows.eq_11,e] at hq
      cases hq
      apply PRAReady.cut
      · apply PRAReady.weaken;exact ih hd r e
      · apply PRAReady.weaken
        repeat' first | strip_ready_cast | exact hC i t hi | rfl | simp only [Formula.at,Formula.neg_subst,Formula.mapRowsNeg,List.map_cons,List.map_nil]
  | ind F t=>
    simp only [StandardProof.mapRows.eq_12,Option.some.injEq] at hq
    subst q
    repeat' first | strip_ready_cast | apply PRAReady.ind | rfl | simp only [Formula.mapRowsAt M.φ M.unary,Formula.mapRowsNeg,Formula.mapRowsInductionFailure M.φ M.unary,List.map_cons,List.map_nil] | simp only [Formula.at,Formula.neg_subst,Formula.mapRowsNeg]
  | least i F t hi=>exact hL i F t hi q hq
end PRAReady

#print axioms PRAReady.mapRows
end ParameterFreeReaders.Buchholz.ID.Candidates
