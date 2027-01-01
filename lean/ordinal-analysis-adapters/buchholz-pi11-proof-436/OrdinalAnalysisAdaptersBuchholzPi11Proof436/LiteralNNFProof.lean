import OrdinalAnalysisAdaptersBuchholzPi11Proof436.LiteralNNFCongr
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open Aperture.Bridge
open L2Logic.Arithmetized L2Logic.L2 L2Logic.ACA0.Context LogicCommon.Hilbert

/-- Relative source-row rules, as literal Hilbert derivations.  These are not
assertions of truth in the standard model.  The atomic leaves remain the
exact finite list of the given source proof. -/
structure LiteralRows (T : L2Form→Prop) (p : PR 2) (op : PR 3) (B : Bank) : Prop where
  closure : ∀ i (_hi : i<B.operators.length) (t : NTerm),
    LiteralSequent T p op [((B.operator i).at t).neg,.row i t true]
  least : ∀ i (_hi : i<B.operators.length) (F : Formula) (t : NTerm),
    LiteralSequent T p op [.row i t false,B.closureFailure i F,F.at t]

theorem literalClosure {T : L2Form→Prop} {p : PR 2} {op : PR 3} {B : Bank}
    (rows : LiteralRows T p op B) (i : Nat) (hi : i<B.operators.length) (t : NTerm) (Δ : Sequent)
    (d : LiteralSequent T p op ((B.operator i).at t::Δ)) :
    LiteralSequent T p op (.row i t true::Δ) := by
  intro n ts Γ h
  have a:=litPositive d (fun F hF=>h F (List.mem_cons_of_mem _ hF))
  apply rows.closure i hi t ts Γ
  intro F hF
  rcases List.mem_cons.mp hF with rfl|hF
  · exact (nnfNeg (T:=T) p op ((B.operator i).at t) n ts).neg.mpr ((FormEquiv.doubleNeg _).mpr a)
  · have he : F=.row i t true:=by simpa using hF
    subst F
    exact h _ (by simp)

theorem literalStandardProof {T : L2Form→Prop} {p : PR 2} {op : PR 3}
    {B : Bank} {truth : Nat→List Nat→Bool} {Δ : Sequent}
    (d : StandardProof B truth Δ) (rows : LiteralRows T p op B)
    (atoms : ∀ A∈d.atomicRoster,LiteralSequent T p op A) : LiteralSequent T p op Δ := by
  induction d with
  | identity A=>exact literalIdentity A
  | arithmetic s args b _=>exact atoms _ (by simp [StandardProof.atomicRoster])
  | arithmeticClause Δ _ _=>exact atoms _ (by simp [StandardProof.atomicRoster])
  | openAxiom Δ _ _=>exact atoms _ (by simp [StandardProof.atomicRoster])
  | weaken h d ih=>
    intro n ts Γ ha
    apply ih atoms ts Γ
    exact fun F hF=>ha F (h F hF)
  | conj Δ A B d e id ie=>
    apply literalConj
    · exact id (fun S hS=>atoms S (by simp [StandardProof.atomicRoster,hS]))
    · exact ie (fun S hS=>atoms S (by simp [StandardProof.atomicRoster,hS]))
  | disj Δ A B r d ih=>exact literalDisj r (ih atoms)
  | all Δ A d ih=>exact literalAll (ih atoms)
  | ex Δ A t d ih=>exact literalEx t (ih atoms)
  | cut Δ A d e id ie=>
    apply literalCut
    · exact id (fun S hS=>atoms S (by simp [StandardProof.atomicRoster,hS]))
    · exact ie (fun S hS=>atoms S (by simp [StandardProof.atomicRoster,hS]))
  | closure Δ i t hi d ih=>exact literalClosure rows i hi t Δ (ih atoms)
  | ind F t=>exact literalInduction p op F t
  | least i F t hi=>exact rows.least i hi F t

/-- In particular an actual one-sided source proof of accessibility of the
added top is a literal L2 proof of that element's membership, whenever
its actual finite arithmetic roster and relative row rules have literal
proofs. No semantic soundness or completeness is used in the transfer. -/
theorem literalTopProof {T : L2Form→Prop} {p : PR 2} {op : PR 3}
    {B : Bank} {truth : Nat→List Nat→Bool}
    (d : StandardProof B truth [.row 0 (.num 0) true])
    (rows : LiteralRows T p op B) (atoms : ∀ A∈d.atomicRoster,LiteralSequent T p op A) :
    L2Logic.ACA0.Derives T (.mem .zero 0) := by
  let ts : Fin 0→PATerm:=Fin.elim0
  have h : Deriv T [] (litFormula p op ts (.row 0 (.num 0) true)) := by
    exact litPositive (literalStandardProof d rows atoms) (by simp)
  have eq:=rowAtomReadback (T:=T) (Γ:=[]) ts 0 (.num 0)
  exact (eq.mp h)

#print axioms literalStandardProof
#print axioms literalTopProof
end ParameterFreeReaders.Buchholz.ID.Candidates
