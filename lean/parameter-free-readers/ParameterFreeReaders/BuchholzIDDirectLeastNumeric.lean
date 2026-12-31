import ParameterFreeReaders.BuchholzIDStrongInduction
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.ND
variable {B : Bank} {truth : Nat→List Nat→Bool}

/-- Failure of ordinary strong induction closure, with arbitrary
full-language predicate template F. -/
def strongFailure (lt : Nat) (F : Formula) : Formula :=
  .ex (.conj (beforeTemplate lt F) F.neg)

theorem strongFailureShift (lt : Nat) (F : Formula) :
    (strongFailure lt F).rename Nat.succ=strongFailure lt F.shiftParams := by
  simp only [strongFailure,Formula.rename,Formula.neg_rename]
  rw [←Formula.shiftParams, beforeTemplateShift]
  rfl

theorem shiftFailure (lt : Nat) (F : Formula) (k : Nat) :
    shiftContext k [strongFailure lt F]=[strongFailure lt (shiftFamily k F)] := by
  induction k with
  | zero => rfl
  | succ k ih => rw [shiftContext,ih,List.map_cons,List.map_nil,shiftFamily,strongFailureShift]

def failureStep (lt : Nat) (F : Formula) (x : NTerm) :
    StandardProof B truth [F.at x,(beforeFormula lt F x).neg,strongFailure lt F] := by
  let A := F.at x
  let H := beforeFormula lt F x
  let Γ := [A,H.neg]
  have d : StandardProof B truth (strongFailure lt F::Γ) := by
    unfold strongFailure
    apply StandardProof.ex _ _ x
    simp only [Formula.at,Formula.subst,Formula.neg_subst]
    change StandardProof B truth (.conj ((beforeTemplate lt F).at x) A.neg::Γ)
    rw [beforeTemplateAt]
    exact .conj _ _ _
      (.weaken (by simp [Sequent.Sub,Γ,H]) (.identity H))
      (.weaken (by simp [Sequent.Sub,Γ,A,Formula.neg_neg]) (.identity A.neg))
  exact .weaken (by simp [Sequent.Sub,Γ,A,H]) d

/-- The leastness instance of the ordinary numeric accessibility row
can be eliminated into ordinary induction alone. -/
def leastNumericDirect (lt : Nat) (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y)
    (F : Formula) (x : NTerm) : StandardProof B truth [F.at x,strongFailure lt F] := by
  apply directStrongInduction lt F [strongFailure lt F] hLt
  intro k t
  rw [shiftFailure]
  exact failureStep lt (shiftFamily k F) t

#print axioms leastNumericDirect
end ParameterFreeReaders.Buchholz.ID.ND
