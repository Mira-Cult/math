import ParameterFreeReaders.BuchholzIDSourceAxioms
import ParameterFreeReaders.BuchholzIDHistoryContext
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.ND
variable {B : Bank} {truth : Nat→List Nat→Bool}

/-- A path invariant has a strict predecessor in the same invariant.
The displayed formula uses the exact two de Bruijn binders (child,
then parent); ambient parameters of Bad are retained. -/
def accessibilityOperatorAt (i r : Nat) : Formula :=
  .all (.disj (.arith r [.var 0,.var 1] false) (.row i (.var 0) true))

def persistentBadAt (r : Nat) (Bad : Formula) : Formula :=
  .all (.disj (.ex (.conj (.arith r [.var 0,.var 1] true) Bad.shiftParams)) Bad.neg)

theorem closureFailureBadAt (i r : Nat) (Bad : Formula) (hB : B.operator i=accessibilityOperatorAt i r) :
    (B.closureFailure i Bad.neg).neg = persistentBadAt r Bad := by
  simp only [Bank.closureFailure,hB,accessibilityOperatorAt,Formula.replace,Formula.neg,
    ↓reduceIte,Formula.neg_neg,persistentBadAt]
  rw [←Formula.shiftParams,Formula.shiftParams_at_var]
  rw [Formula.shiftParams,Formula.neg_rename,Formula.neg_neg]
  rfl

/-- Literal exclusion of a persistent bad path by the ordinary ID
leastness axiom. Bad may mention any later row in the finite bank.
No semantic accessibility premise is used. -/
def excludePersistentBadAt (i r : Nat) (Bad : Formula) (t : NTerm)
    (hB : B.operator i=accessibilityOperatorAt i r) (hi : i<B.operators.length)
    (d : StandardProof B truth [persistentBadAt r Bad]) :
    StandardProof B truth [.row i t false,(Bad.at t).neg] := by
  rw [←closureFailureBadAt i r Bad hB] at d
  apply StandardProof.cut _ (B.closureFailure i Bad.neg)
  · apply StandardProof.weaken _ (.least i Bad.neg t hi)
    rw [Formula.at,Formula.neg_subst,←Formula.at]
    simp [Sequent.Sub]
  · exact .weaken (by simp [Sequent.Sub]) d
/-- Complement of the accessibility row is itself a postfixed bad
invariant. This follows from the exact row closure rule, not from an
external infinite-path principle. -/
def inaccessiblePersistentAt (i r : Nat) (hB : B.operator i=accessibilityOperatorAt i r)
    (hi : i<B.operators.length) : StandardProof B truth [persistentBadAt r (.row i (.var 0) false)] := by
  unfold persistentBadAt
  apply StandardProof.all [] _
  apply mergeDisj
  let A := (accessibilityOperatorAt i r).at (.var 0)
  have hd : StandardProof B truth [.row i (.var 0) true,A.neg] :=
    .closure [A.neg] i (.var 0) hi (by rw [hB]; exact .identity A)
  simpa [A,accessibilityOperatorAt,Formula.at,Formula.subst,Formula.neg,Formula.shiftParams,
    Formula.rename,NTerm.rename,NTerm.subst,argSub,subLift,renLift] using hd

#print axioms inaccessiblePersistentAt
#print axioms closureFailureBadAt
#print axioms excludePersistentBadAt
end ParameterFreeReaders.Buchholz.ID.ND
