import ParameterFreeReaders.BuchholzIDStandard
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID
namespace StandardProof
variable {B : Bank} {truth : Nat→List Nat→Bool} {Γ : Sequent}
/-- The actual finite ordered list of nonlogical rank-zero leaves.
Retaining the mixed leaves is important: open equality substitution
may have row literals, not just arithmetic literals. -/
def atomicRoster : {Γ : Sequent} → StandardProof B truth Γ → List Sequent
  | _, .arithmetic s args b _ => [[.arith s args b]]
  | _, .arithmeticClause Γ _ _ => [Γ]
  | _, .openAxiom Γ _ _ => [Γ]
  | _, .identity _ => []
  | _, .ind .. => []
  | _, .least .. => []
  | _, .weaken _ d => d.atomicRoster
  | _, .disj _ _ _ _ d => d.atomicRoster
  | _, .all _ _ d => d.atomicRoster
  | _, .ex _ _ _ d => d.atomicRoster
  | _, .closure _ _ _ _ d => d.atomicRoster
  | _, .cut _ _ d e => d.atomicRoster ++ e.atomicRoster
  | _, .conj _ _ _ d e => d.atomicRoster ++ e.atomicRoster

theorem atomicRosterRankZero (d : StandardProof B truth Γ) :
    ∀ Δ∈d.atomicRoster, ∀ A∈Δ, A.rank=0 := by
  induction d with
  | arithmetic s args b h => simp [atomicRoster, Formula.rank]
  | arithmeticClause Γ hall h => 
    simp only [atomicRoster,List.mem_singleton,forall_eq]
    intro A ha
    have h:=hall A ha
    cases A <;> simp_all [Formula.arithmeticLiteral, Formula.rank]
  | openAxiom Γ hall h => simpa [atomicRoster] using hall
  | identity | ind | least => simp [atomicRoster]
  | weaken h d ih => exact ih
  | disj _ _ _ _ d ih => exact ih
  | all _ _ d ih => exact ih
  | ex _ _ _ d ih => exact ih
  | closure _ _ _ _ d ih => exact ih
  | cut Γ C d e id ie =>
    intro Δ h A hA
    have h':=List.mem_append.mp h
    exact h'.elim (fun h=>id Δ h A hA) (fun h=>ie Δ h A hA)
  | conj Γ C D d e id ie =>
    intro Δ h A hA
    have h':=List.mem_append.mp h
    exact h'.elim (fun h=>id Δ h A hA) (fun h=>ie Δ h A hA)

theorem atomicRosterValid (d : StandardProof B truth Γ) :
    ∀ Δ∈d.atomicRoster, OpenAxValid truth Δ := by
  induction d with
  | arithmetic s args b h =>
    intro Δ hΔ
    have h' : Δ=[.arith s args b] := by simpa [atomicRoster] using hΔ
    subst Δ
    exact ClosedAxValid.toOpen (Or.inr (fun env=>⟨s,args,b,by simp,h env⟩))
  | arithmeticClause Γ hall h =>
    intro Δ hΔ
    have h' : Δ=Γ := by simpa [atomicRoster] using hΔ
    subst Δ
    exact ClosedAxValid.toOpen (Or.inr h)
  | openAxiom Γ hall h =>
    intro Δ hΔ
    have he : Δ=Γ := by simpa [atomicRoster] using hΔ
    rw [he]
    exact h
  | identity | least | ind => simp [atomicRoster]
  | weaken h d ih => exact ih
  | disj _ _ _ _ d ih => exact ih
  | all _ _ d ih => exact ih
  | ex _ _ _ d ih => exact ih
  | closure _ _ _ _ d ih => exact ih
  | cut Γ C d e id ie =>
    intro Δ h
    exact (List.mem_append.mp h).elim (id Δ) (ie Δ)
  | conj Γ C D d e id ie =>
    intro Δ h
    exact (List.mem_append.mp h).elim (id Δ) (ie Δ)

/-- Local rechecking is sufficient: no global arithmetic truth
predicate is being transferred to the destination calculus. -/
noncomputable def recheckAtomic {truth' : Nat → List Nat → Bool}
    (d : StandardProof B truth Γ)
    (ha : ∀ Δ, Δ∈d.atomicRoster → OpenAxValid truth' Δ) :
    StandardProof B truth' Γ := by
  induction d with
  | identity A=>exact .identity A
  | arithmetic s args b h=>
    exact .openAxiom _ (by simp [Formula.rank]) (ha _ (by simp [atomicRoster]))
  | arithmeticClause Γ hall h=>
    apply StandardProof.openAxiom Γ
    · intro A he
      have h:=hall A he
      cases A <;> simp_all [Formula.arithmeticLiteral,Formula.rank]
    · exact ha _ (by simp [atomicRoster])
  | openAxiom Γ hall h=>exact .openAxiom Γ hall (ha _ (by simp [atomicRoster]))
  | weaken h d ih=>exact .weaken h (ih ha)
  | conj Γ A D d e id ie=>
    exact .conj Γ A D (id (fun Δ h=>ha Δ (by simp [atomicRoster,h])))
      (ie (fun Δ h=>ha Δ (by simp [atomicRoster,h])))
  | disj Γ A D r d ih=>exact .disj Γ A D r (ih ha)
  | all Γ A d ih=>exact .all Γ A (ih ha)
  | ex Γ A t d ih=>exact .ex Γ A t (ih ha)
  | cut Γ A d e id ie=>
    exact .cut Γ A (id (fun Δ h=>ha Δ (by simp [atomicRoster,h])))
      (ie (fun Δ h=>ha Δ (by simp [atomicRoster,h])))
  | closure Γ i t hi d ih=>exact .closure Γ i t hi (ih ha)
  | ind F t=>exact .ind F t
  | least i F t hi=>exact .least i F t hi

#print axioms atomicRosterValid
#print axioms atomicRosterRankZero
#print axioms recheckAtomic
end StandardProof
end ParameterFreeReaders.Buchholz.ID
