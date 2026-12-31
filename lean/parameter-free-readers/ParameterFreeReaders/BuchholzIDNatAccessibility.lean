import ParameterFreeReaders.BuchholzIDRowEquality
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.ND
variable {B : Bank} {truth : Nat→List Nat→Bool}

def natAccBaseAt (i r : Nat) (hLt : ∀ y x,truth r [y,x]=true ↔ y<x) :
    StandardProof B truth [(accessibilityOperatorAt i r).at (.num 0)] := by
  apply StandardProof.all [] _
  apply StandardProof.disj [] _ _ false
  apply StandardProof.arithmetic
  intro e
  change truth r [e 0,0]=false
  cases h:truth r [e 0,0] with
  | false => rfl
  | true => exact False.elim (Nat.not_lt_zero _ ((hLt _ _).mp h))

/-- Actual induction-step proof for the numeric accessibility row. -/
def natAccStepAt (i r eq : Nat) (hB : B.operator i=accessibilityOperatorAt i r) (hi : i<B.operators.length)
    (hLt : ∀ y x,truth r [y,x]=true ↔ y<x)
    (hEq : ∀ y x,truth eq [y,x]=true ↔ y=x) :
    StandardProof B truth [(accessibilityOperatorAt i r).inductionFailure.neg] := by
  unfold Formula.inductionFailure
  simp only [Formula.neg,Formula.neg_neg]
  apply StandardProof.all [] _
  apply mergeDisj
  apply StandardProof.all _ _
  apply mergeDisj
  let Y := Formula.row i (.var 0) true
  let X := Formula.row i (.var 1) true
  let R := Formula.arith r [.var 0,.shifted 1 0] false
  let E := Formula.arith eq [.var 0,.var 1] true
  let F := (accessibilityOperatorAt i r).at (.var 1)
  change StandardProof B truth [Y,R,F.neg]
  apply StandardProof.cut _ E
  · let Γ : Sequent := [E,Y,R]
    have d : StandardProof B truth (F.neg::Γ) := by
      apply StandardProof.ex _ _ (.var 0)
      change StandardProof B truth (.conj (.arith r [.var 0,.var 1] true) Y.neg::Γ)
      apply StandardProof.conj
      · let S : Sequent := [.arith r [.var 0,.var 1] true,E,R]
        have a : StandardProof B truth S := by
          apply StandardProof.arithmeticClause
          · intro p hp; simp [S] at hp; rcases hp with rfl|rfl|rfl <;> trivial
          · intro env
            by_cases h : env 0<env 1+1
            · by_cases he : env 0=env 1
              · exact ⟨eq,[.var 0,.var 1],true,by simp [S,E],(hEq _ _).mpr he⟩
              · exact ⟨r,[.var 0,.var 1],true,by simp [S],(hLt _ _).mpr (by change env 0<env 1; omega)⟩
            · have hf : truth r [env 0,env 1+1]=false := by
                cases ht:truth r [env 0,env 1+1] with
                | false=>rfl
                | true=>exact False.elim (h ((hLt _ _).mp ht))
              exact ⟨r,[.var 0,.shifted 1 0],false,by simp [S,R],hf⟩
        exact .weaken (by simp [Sequent.Sub,S,Γ]) a
      · exact .weaken (by simp [Sequent.Sub,Y,Γ,Formula.neg_neg]) (.identity Y.neg)
    exact .weaken (by simp [Sequent.Sub,Γ]) d
  · apply StandardProof.cut _ X
    · have d : StandardProof B truth [X,F.neg] := .closure [F.neg] i (.var 1) hi (by rw [hB]; exact .identity F)
      exact .weaken (by simp [Sequent.Sub]) d
    · have eqRef : ∀ y,truth eq [y,y]=true := fun y=>(hEq _ _).mpr rfl
      have rCong : ∀ y z x,truth eq [z,x]=true → truth r [y,z]=true → truth r [y,x]=true := by
        intro y z x he hr
        rw [(hEq _ _).mp he] at hr
        exact hr
      have d := rowEqualityAt i r eq hB hi eqRef rCong (.var 1)
      have d' : StandardProof B truth [(stableRowAt i eq).at (.var 1),X.neg] := .weaken (by simp [Sequent.Sub,X,Formula.neg]) d
      have d'' : StandardProof B truth [.disj E.neg Y,X.neg] :=
        universalApply [X.neg] _ (.var 0) d'
      apply StandardProof.cut _ (.disj E.neg Y)
      · exact .weaken (by simp [Sequent.Sub]) d''
      · change StandardProof B truth (.conj E.neg.neg Y.neg::X.neg::E.neg::Y::R::F.neg::[])
        rw [Formula.neg_neg]
        apply StandardProof.conj
        · exact .weaken (by simp [Sequent.Sub]) (.identity E)
        · exact .weaken (by simp [Sequent.Sub,Formula.neg_neg]) (.identity Y.neg)
/-- Literal ordinary induction proves every natural accessible for
strict numerical order. -/
def natAccAllAt (i r eq : Nat) (hB : B.operator i=accessibilityOperatorAt i r) (hi : i<B.operators.length)
    (hLt : ∀ y x,truth r [y,x]=true ↔ y<x)
    (hEq : ∀ y x,truth eq [y,x]=true ↔ y=x)
    (t : NTerm) : StandardProof B truth [.row i t true] := by
  apply StandardProof.closure [] i t hi
  rw [hB]
  let F := accessibilityOperatorAt i r
  apply StandardProof.cut _ (F.inductionFailure)
  · apply StandardProof.cut _ (F.at (.num 0))
    · exact .weaken (by simp [Sequent.Sub,F]) (natAccBaseAt i r hLt)
    · exact .weaken (by simp [Sequent.Sub,F]) (.ind F t)
  · exact .weaken (by simp [Sequent.Sub,F]) (natAccStepAt i r eq hB hi hLt hEq)

/-- A persistent bad subset of natural numbers is empty, even for
parameters in later rows: literal source induction and leastness. -/
def natNoPersistentAt (i r eq : Nat) (Bad : Formula) (hB : B.operator i=accessibilityOperatorAt i r)
    (hi : i<B.operators.length) (hLt : ∀ y x,truth r [y,x]=true ↔ y<x)
    (hEq : ∀ y x,truth eq [y,x]=true ↔ y=x) (d : StandardProof B truth [persistentBadAt r Bad])
    (t : NTerm) : StandardProof B truth [(Bad.at t).neg] := by
  apply StandardProof.cut _ (.row i t true)
  · exact .weaken (by simp [Sequent.Sub]) (natAccAllAt i r eq hB hi hLt hEq t)
  · exact .weaken (by simp [Sequent.Sub,Formula.neg]) (excludePersistentBadAt i r Bad t hB hi d)
/-- Least-number principle in its ordinary finite source sequent:
if Bad(t), there exists a numerically least Bad.  Bad is any full
language formula, not restricted to earlier rows. -/
def leastWitness (r : Nat) (Bad : Formula) : Formula :=
  .ex (.conj (.all (.disj (.arith r [.var 0,.var 1] false) Bad.shiftParams.neg)) Bad)

theorem leastWitnessFailure (r : Nat) (Bad : Formula) :
    (persistentBadAt r Bad).neg=leastWitness r Bad := by
  simp [persistentBadAt,leastWitness,Formula.neg,Formula.neg_neg]

def leastNumberAt (i r eq : Nat) (Bad : Formula) (hB : B.operator i=accessibilityOperatorAt i r)
    (hi : i<B.operators.length) (hLt : ∀ y x,truth r [y,x]=true ↔ y<x)
    (hEq : ∀ y x,truth eq [y,x]=true ↔ y=x) (t : NTerm) :
    StandardProof B truth [(Bad.at t).neg,leastWitness r Bad] := by
  rw [←leastWitnessFailure,←closureFailureBadAt i r Bad hB,Formula.neg_neg]
  apply StandardProof.cut _ (.row i t true)
  · exact .weaken (by simp [Sequent.Sub]) (natAccAllAt i r eq hB hi hLt hEq t)
  · have d := StandardProof.least (B:=B) (truth:=truth) i Bad.neg t hi
    rw [Formula.at,Formula.neg_subst,←Formula.at] at d
    exact .weaken (by simp [Sequent.Sub,Formula.neg]) d
#print axioms leastNumberAt
#print axioms natAccBaseAt
#print axioms natAccStepAt
#print axioms natAccAllAt
#print axioms natNoPersistentAt
end ParameterFreeReaders.Buchholz.ID.ND
