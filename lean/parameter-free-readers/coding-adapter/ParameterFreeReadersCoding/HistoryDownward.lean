import ParameterFreeReaders.BuchholzIDNatAccessibility
import ParameterFreeReadersCoding.HistoryConeCode
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.ND
variable {B : Bank} {truth : Nat → List Nat → Bool}

/-- The accessibility row itself is downward closed. Leastness is
needed: mere prefixed closure does not imply this property. -/
def downwardAll (i r : Nat) (hB : B.operator i=accessibilityOperatorAt i r)
    (hi : i<B.operators.length) (x : NTerm) :
    StandardProof B truth [(accessibilityOperatorAt i r).at x,.row i x false] := by
  let F := accessibilityOperatorAt i r
  let C := B.closureFailure i F
  have d : StandardProof B truth [C.neg] := by
    unfold C
    rw [Bank.closureFailure,hB]
    simp only [Formula.neg]
    apply StandardProof.all [] _
    apply mergeDisj
    change StandardProof B truth [F,((accessibilityOperatorAt i r).replace i F.shiftParams).neg]
    unfold F accessibilityOperatorAt
    apply StandardProof.all _ _
    apply mergeDisj
    let R := Formula.arith r [.var 0,.var 1] true
    let Y := Formula.row i (.var 0) true
    let G := ((accessibilityOperatorAt i r).replace i F.shiftParams).neg.rename Nat.succ
    change StandardProof B truth [Y,R.neg,G]
    have d₀ : StandardProof B truth [G,Y,R.neg] := by
      unfold G
      simp only [accessibilityOperatorAt,Formula.replace,Formula.neg,Formula.rename,Formula.shiftParams,
        renLift,NTerm.rename,Formula.at,List.map_cons,List.map_nil]
      apply StandardProof.ex _ _ (.var 0)
      -- child chosen is the actual current predecessor
      change StandardProof B truth [.conj R (F.at (.var 0)).neg,Y,R.neg]
      apply StandardProof.conj
      · exact .weaken (by simp [Sequent.Sub,R,Formula.neg]) (.identity R)
      · exact .weaken (by simp [Sequent.Sub,Y,R,Formula.neg])
          (.closure [(F.at (.var 0)).neg] i (.var 0) hi (by rw [hB]; exact .identity (F.at (.var 0))))
    exact .weaken (by simp [Sequent.Sub]) d₀
  apply StandardProof.cut _ C
  · exact .weaken (by simp [Sequent.Sub,F,C]) (.least i F x hi)
  · exact .weaken (by simp [Sequent.Sub,C]) d

def downwardPoint (i r : Nat) (hB : B.operator i=accessibilityOperatorAt i r)
    (hi : i<B.operators.length) (x y : NTerm) :
    StandardProof B truth [.row i y true,.arith r [y,x] false,.row i x false] := by
  let A := Formula.arith r [y,x] true
  let Y := Formula.row i y true
  let X := Formula.row i x true
  let F := Formula.disj A.neg Y
  have p : StandardProof B truth [F,X.neg] := by
    have d := downwardAll (truth:=truth) i r hB hi x
    change StandardProof B truth [.all _,X.neg] at d
    let d' := universalApply [X.neg] _ y d
    cases x <;> cases y <;> exact d'
  apply StandardProof.cut _ F
  · exact .weaken (by simp [Sequent.Sub,F,A,X,Y,Formula.neg]) p
  · change StandardProof B truth [.conj A.neg.neg Y.neg,Y,A.neg,X.neg]
    rw [Formula.neg_neg]
    exact .conj _ A Y.neg
      (.weaken (by simp [Sequent.Sub]) (.identity A))
      (.weaken (by simp [Sequent.Sub,Formula.neg_neg]) (.identity Y.neg))

#print axioms downwardPoint
#print axioms downwardAll
end ParameterFreeReaders.Buchholz.ID.ND
