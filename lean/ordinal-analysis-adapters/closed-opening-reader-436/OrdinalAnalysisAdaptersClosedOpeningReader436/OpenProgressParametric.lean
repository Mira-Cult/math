import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressBound
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID
/-- One ordinary source tree with universally valid arithmetic leaves.
The parameter is not available to the choice of numerical terms, cuts,
row operators, or proof branches. -/
inductive ParametricProof {V : Type} (B : Bank)
    (truth : V → Nat → List Nat → Bool) : Sequent → Type where
  | identity (A : Formula) : ParametricProof B truth [A,A.neg]
  | arithmetic (s : Nat) (args : List NTerm) (b : Bool)
      (h : ∀ v env,truth v s (args.map (NTerm.eval env))=b) :
      ParametricProof B truth [.arith s args b]
  | arithmeticClause (Γ : Sequent) (hall : ∀ p∈Γ,p.arithmeticLiteral)
      (h : ∀ v env,∃ s args b,Formula.arith s args b∈Γ ∧ truth v s (args.map (NTerm.eval env))=b) :
      ParametricProof B truth Γ
  | openAxiom (Γ : Sequent) (hall : ∀ p∈Γ,p.rank=0) (h : ∀ v,OpenAxValid (truth v) Γ) :
      ParametricProof B truth Γ
  | weaken {Γ Δ : Sequent} (h : Γ.Sub Δ) : ParametricProof B truth Γ → ParametricProof B truth Δ
  | conj (Γ : Sequent) (A D : Formula) : ParametricProof B truth (A::Γ) →
      ParametricProof B truth (D::Γ) → ParametricProof B truth (.conj A D::Γ)
  | disj (Γ : Sequent) (A D : Formula) (right : Bool) :
      ParametricProof B truth ((if right then D else A)::Γ) → ParametricProof B truth (.disj A D::Γ)
  | all (Γ : Sequent) (A : Formula) :
      ParametricProof B truth (A::Γ.map (Formula.rename Nat.succ)) → ParametricProof B truth (.all A::Γ)
  | ex (Γ : Sequent) (A : Formula) (t : NTerm) :
      ParametricProof B truth (A.at t::Γ) → ParametricProof B truth (.ex A::Γ)
  | cut (Γ : Sequent) (C : Formula) : ParametricProof B truth (C::Γ) →
      ParametricProof B truth (C.neg::Γ) → ParametricProof B truth Γ
  | closure (Γ : Sequent) (i : Nat) (t : NTerm) (hi : i<B.operators.length) :
      ParametricProof B truth ((B.operator i).at t::Γ) → ParametricProof B truth (.row i t true::Γ)
  | ind (F : Formula) (t : NTerm) :
      ParametricProof B truth [(F.at (.num 0)).neg,F.inductionFailure,F.at t]
  | least (i : Nat) (F : Formula) (t : NTerm) (hi : i<B.operators.length) :
      ParametricProof B truth [.row i t false,B.closureFailure i F,F.at t]

namespace ParametricProof
variable {V : Type} {B : Bank} {truth : V → Nat → List Nat → Bool} {Γ : Sequent}

def instantiate (v : V) : {Δ : Sequent} → ParametricProof B truth Δ → StandardProof B (truth v) Δ
  | _, .identity A => .identity A
  | _, .arithmetic s args b h => .arithmetic s args b (h v)
  | _, .arithmeticClause Γ hall h => .arithmeticClause Γ hall (h v)
  | _, .openAxiom Γ hall h => .openAxiom Γ hall (h v)
  | _, .weaken h d => .weaken h (instantiate v d)
  | _, .conj Γ A D d e => .conj Γ A D (instantiate v d) (instantiate v e)
  | _, .disj Γ A D right d => .disj Γ A D right (instantiate v d)
  | _, .all Γ A d => .all Γ A (instantiate v d)
  | _, .ex Γ A t d => .ex Γ A t (instantiate v d)
  | _, .cut Γ C d e => .cut Γ C (instantiate v d) (instantiate v e)
  | _, .closure Γ i t hi d => .closure Γ i t hi (instantiate v d)
  | _, .ind F t => .ind F t
  | _, .least i F t hi => .least i F t hi

theorem compileIndependent (d : ParametricProof B truth Γ) (v w : V) :
    (d.instantiate v).compile=(d.instantiate w).compile := by
  induction d <;> simp [instantiate,StandardProof.compile, *]

theorem compileClosedIndependent (d : ParametricProof B truth Γ) (v w : V) :
    (d.instantiate v).compileClosed=(d.instantiate w).compileClosed :=
  congrArg (fun h=>h.subst (fun _=>.num 0)) (d.compileIndependent v w)

/-- The uniform, literal ordinary proof source consumed by ordinal extraction;
no valuation occurs in the chosen proof tree or its bank. -/
noncomputable def toProgressSource {R : Nat→Nat→Prop} [IsWellOrder Nat R]
    {baseTruth : Nat→List Nat→Bool} {r p b : Nat}
    (hB : B.scoped)
    (d : ParametricProof B (OpenProgress.thresholdTruth R baseTruth p)
      [OpenProgress.E r p,OpenProgress.P p (.num b) true]) :
    OpenProgress.UniformProgressSource R baseTruth r p b B := by
  have closed : ∀ f∈[OpenProgress.E r p,OpenProgress.P p (.num b) true],f.free=[] := by
    intro f h
    rcases List.mem_cons.mp h with rfl | h
    · rfl
    · obtain rfl := List.mem_singleton.mp h
      rfl
  have h := (d.instantiate 0).compileClosedCorrect hB closed
  refine ⟨(d.instantiate 0).compileClosed,h.1,h.2.1,h.2.2.2.2,?_,h.2.2.2.1⟩
  intro y
  rw [d.compileClosedIndependent 0 y]
  exact ((d.instantiate y).compileClosedCorrect hB closed).2.2.1

#print axioms compileClosedIndependent
#print axioms toProgressSource
end ParametricProof
end ParameterFreeReaders.Buchholz.ID
