import ParameterFreeReaders.BuchholzIDAccessibilitySource
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.ND
variable {B : Bank} {truth : Nat→List Nat→Bool}

def stableRowAt (i eq : Nat) : Formula :=
  .all (.disj (.arith eq [.var 0,.var 1] false) (.row i (.var 0) true))

def badStabilityAt (i eq : Nat) (t : NTerm) : Formula :=
  .ex (.conj (.arith eq [.var 0,t.rename Nat.succ] true) (.row i (.var 0) false))

theorem stableRowAtNegAtIndex (i eq : Nat) (t : NTerm) : ((stableRowAt i eq).at t).neg = badStabilityAt i eq t := by
  cases t <;> rfl

/-- Row transport needs no extra equality axiom for the fresh row.
It is obtained from leastness of the equality-stable subclass, using
only arithmetic equality and relation invariance. -/
def rowStableProgressAt (i r eq : Nat) (hB : B.operator i=accessibilityOperatorAt i r) (hi : i<B.operators.length)
    (eqRef : ∀ y,truth eq [y,y]=true)
    (rCong : ∀ y z x,truth eq [z,x]=true → truth r [y,z]=true → truth r [y,x]=true) :
    StandardProof B truth [(B.closureFailure i (stableRowAt i eq)).neg] := by
  rw [Bank.closureFailure,hB]
  simp only [Formula.neg,accessibilityOperatorAt,Formula.replace,Formula.neg_neg]
  rw [←Formula.shiftParams,Formula.shiftParams_at_var]
  apply StandardProof.all [] _
  apply mergeDisj
  unfold stableRowAt at ⊢
  apply StandardProof.all _ _
  apply mergeDisj
  apply StandardProof.closure _ i (.var 0) hi
  rw [hB]
  apply StandardProof.all _ _
  apply mergeDisj
  let Γ : Sequent := [.row i (.var 0) true,.arith r [.var 0,.var 1] false,.arith eq [.var 1,.var 2] false]
  let Q : Formula := .conj (.arith r [.var 0,.var 3] true)
    (.ex (.conj (.arith eq [.var 0,.var 1] true) (.row i (.var 0) false)))
  change StandardProof B truth (Γ ++ [.ex Q])
  apply StandardProof.weaken _ (StandardProof.ex Γ Q (.var 0) ?_)
  · simp [Sequent.Sub,Γ]
  · change StandardProof B truth (.conj (.arith r [.var 0,.var 2] true)
        (.ex (.conj (.arith eq [.var 0,.var 1] true) (.row i (.var 0) false)))::Γ)
    apply StandardProof.conj
    · let A : Sequent := [.arith r [.var 0,.var 2] true,.arith r [.var 0,.var 1] false,.arith eq [.var 1,.var 2] false]
      have d : StandardProof B truth A := by
        apply StandardProof.arithmeticClause
        · intro p hp; simp [A] at hp; rcases hp with rfl|rfl|rfl <;> trivial
        · intro env
          by_cases he : truth eq [env 1,env 2]=true
          · by_cases hr : truth r [env 0,env 1]=true
            · exact ⟨r,[.var 0,.var 2],true,by simp [A],rCong _ _ _ he hr⟩
            · exact ⟨r,[.var 0,.var 1],false,by simp [A],by cases h:truth r [env 0,env 1] <;> simp_all [NTerm.eval]⟩
          · exact ⟨eq,[.var 1,.var 2],false,by simp [A],by cases h:truth eq [env 1,env 2] <;> simp_all [NTerm.eval]⟩
      exact .weaken (by simp [Sequent.Sub,A,Γ]) d
    · apply StandardProof.ex _ _ (.var 0)
      change StandardProof B truth (.conj (.arith eq [.var 0,.var 0] true) (.row i (.var 0) false)::Γ)
      apply StandardProof.conj
      · exact .weaken (by simp [Sequent.Sub,Γ]) (.arithmetic eq [.var 0,.var 0] true (fun env=>eqRef (env 0)))
      · exact .weaken (by simp [Sequent.Sub,Γ,Formula.neg]) (.identity (.row i (.var 0) false))
/-- Exact source derivation of equality stability for the accessibility row. -/
def rowEqualityAt (i r eq : Nat) (hB : B.operator i=accessibilityOperatorAt i r) (hi : i<B.operators.length)
    (eqRef : ∀ y,truth eq [y,y]=true)
    (rCong : ∀ y z x,truth eq [z,x]=true → truth r [y,z]=true → truth r [y,x]=true)
    (t : NTerm) : StandardProof B truth [.row i t false,(stableRowAt i eq).at t] := by
  apply StandardProof.cut _ (B.closureFailure i (stableRowAt i eq))
  · exact .weaken (by simp [Sequent.Sub]) (.least i (stableRowAt i eq) t hi)
  · exact .weaken (by simp [Sequent.Sub]) (rowStableProgressAt i r eq hB hi eqRef rCong)
#print axioms rowStableProgressAt
#print axioms rowEqualityAt
end ParameterFreeReaders.Buchholz.ID.ND
