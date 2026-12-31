import ParameterFreeReaders.BuchholzIDNatAccessibility
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.ND
variable {B : Bank} {truth : Nat→List Nat→Bool}

/-- Bad predecessor with child variable 0, parent parameter 1. -/
def badChild (i r : Nat) : Formula :=
  .conj (.arith r [.var 0,.var 1] true) (.row i (.var 0) false)

theorem leastWitnessShift (r : Nat) (Bad : Formula) :
    (leastWitness r Bad).rename Nat.succ=leastWitness r Bad.shiftParams := by
  simp only [leastWitness,Formula.rename,Formula.neg_rename,Formula.shiftParams,Formula.rename_comp]
  congr 6
  funext k
  cases k <;> rfl

/-- Exact full-language least inaccessible child selection. Numeric
induction is charged to the separate strict-numeric row j. -/
def leastBadChild (i j r lt eq : Nat)
    (hB : B.operator i=accessibilityOperatorAt i r) (hi : i<B.operators.length)
    (hN : B.operator j=accessibilityOperatorAt j lt) (hj : j<B.operators.length)
    (hLt : ∀ y x,truth lt [y,x]=true ↔ y<x)
    (hEq : ∀ y x,truth eq [y,x]=true ↔ y=x) :
    StandardProof B truth [.all (.disj (leastWitness lt (badChild i r)) (.row i (.var 0) true))] := by
  apply StandardProof.all [] _
  apply mergeDisj
  let Q := badChild i r
  let A := Formula.row i (.var 0) true
  let C := leastWitness lt Q
  change StandardProof B truth [A,C]
  apply StandardProof.cut _ (.ex Q)
  · have d := inaccessiblePersistentAt (truth:=truth) i r hB hi
    have d' : StandardProof B truth [.disj (.ex Q) A] := universalApply [] _ (.var 0) d
    apply StandardProof.cut _ (.disj (.ex Q) A)
    · exact .weaken (by simp [Sequent.Sub]) d'
    · change StandardProof B truth (.conj (Formula.ex Q).neg A.neg::(.ex Q)::A::C::[])
      apply StandardProof.conj
      · exact .weaken (by simp [Sequent.Sub,Formula.neg_neg]) (.identity (Formula.ex Q).neg)
      · exact .weaken (by simp [Sequent.Sub,Formula.neg_neg]) (.identity A.neg)
  · change StandardProof B truth (.all Q.neg::A::C::[])
    apply StandardProof.all _ _
    simp only [List.map_cons,List.map_nil,C,leastWitnessShift]
    have d := leastNumberAt j lt eq Q.shiftParams hN hj hLt hEq (.var 0)
    rw [Formula.shiftParams_at_var] at d
    exact .weaken (by simp [Sequent.Sub]) d
#print axioms leastBadChild
end ParameterFreeReaders.Buchholz.ID.ND
