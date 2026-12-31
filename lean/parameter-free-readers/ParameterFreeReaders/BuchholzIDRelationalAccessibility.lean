import ParameterFreeReaders.BuchholzIDLeastChildUnique
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.ND
variable {B : Bank} {truth : Nat→List Nat→Bool}

/-- Child/parent are the first two numeric names; unlike the old
numeric relation symbol, R may mention any earlier row. -/
def relAt (R : Formula) (y x : NTerm) : Formula :=
  R.subst (fun | 0=>y | 1=>x | n+2=>.var n)

def relationOperator (i : Nat) (R : Formula) : Formula :=
  .all (.disj R.neg (.row i (.var 0) true))

def relationPersistent (R Bad : Formula) : Formula :=
  .all (.disj (.ex (.conj R Bad.shiftParams)) Bad.neg)

theorem relationFailure (i : Nat) (R Bad : Formula)
    (hB : B.operator i=relationOperator i R) (hR : R.lower i) :
    (B.closureFailure i Bad.neg).neg=relationPersistent R Bad := by
  simp only [Bank.closureFailure,hB,relationOperator,Formula.replace,Formula.neg,
    ↓reduceIte,Formula.neg_neg,relationPersistent]
  rw [Formula.replaceLower _ _ _ ((Formula.lower_neg _ _).mpr hR)]
  rw [Formula.neg_neg,←Formula.shiftParams,Formula.shiftParams_at_var]
  rw [Formula.shiftParams,Formula.neg_rename,Formula.neg_neg]
  rfl

/-- Exclusion of a persistent definable path for a genuinely relative
edge relation, using full-language leastness, not a semantic axiom. -/
def excludeRelationBad (i : Nat) (R Bad : Formula) (t : NTerm)
    (hB : B.operator i=relationOperator i R) (hR : R.lower i) (hi : i<B.operators.length)
    (d : StandardProof B truth [relationPersistent R Bad]) :
    StandardProof B truth [.row i t false,(Bad.at t).neg] := by
  rw [←relationFailure i R Bad hB hR] at d
  apply StandardProof.cut _ (B.closureFailure i Bad.neg)
  · apply StandardProof.weaken _ (.least i Bad.neg t hi)
    rw [Formula.at,Formula.neg_subst,←Formula.at]
    simp [Sequent.Sub]
  · exact .weaken (by simp [Sequent.Sub]) d

/-- Every nonmember of the relative accessibility row has a child
which is again a nonmember. -/
def relationInaccessible (i : Nat) (R : Formula) (hB : B.operator i=relationOperator i R)
    (hi : i<B.operators.length) (hR : ∀ j∈R.free,j<2) :
    StandardProof B truth [relationPersistent R (.row i (.var 0) false)] := by
  unfold relationPersistent
  apply StandardProof.all [] _
  apply mergeDisj
  let A := (relationOperator i R).at (.var 0)
  have hd : StandardProof B truth [.row i (.var 0) true,A.neg] :=
    .closure [A.neg] i (.var 0) hi (by rw [hB]; exact .identity A)
  -- R's bound child and parent names stay at their positions here.
  have he : A.neg=.ex (.conj R (.row i (.var 0) false)) := by
    unfold A relationOperator Formula.at
    have h : R.subst (subLift (argSub (.var 0)))=R := by
      calc
        _=R.subst NTerm.var := by
          apply Formula.subst_congr
          intro j hj
          have hlt:=hR j hj
          have hcases : j=0 ∨ j=1 := by omega
          rcases hcases with rfl|rfl <;> rfl
        _=R := Formula.subst_var R
    simp only [Formula.subst,Formula.neg,Formula.neg_neg, Formula.neg_subst, h]
    rfl
  rw [he] at hd
  exact hd

def relationBadChild (i : Nat) (R : Formula) : Formula :=
  .conj R (.row i (.var 0) false)

/-- Full-language least child selection for the relative edge
relation.  The finite numeric row supplies the ordinary least number
principle for a formula containing any row. -/
def relationLeastChild (i j lt eq : Nat) (R : Formula)
    (hB : B.operator i=relationOperator i R) (hi : i<B.operators.length)
    (hR : ∀ n∈R.free,n<2)
    (hN : B.operator j=accessibilityOperatorAt j lt) (hj : j<B.operators.length)
    (hLt : ∀ y x,truth lt [y,x]=true ↔ y<x)
    (hEq : ∀ y x,truth eq [y,x]=true ↔ y=x) :
    StandardProof B truth [.all (.disj (leastWitness lt (relationBadChild i R)) (.row i (.var 0) true))] := by
  apply StandardProof.all [] _
  apply mergeDisj
  let Q := relationBadChild i R
  let A := Formula.row i (.var 0) true
  let C := leastWitness lt Q
  change StandardProof B truth [A,C]
  apply StandardProof.cut _ (.ex Q)
  · have d := relationInaccessible (truth:=truth) i R hB hi hR
    have d' := universalApply [] _ (.var 0) d
    have he : R.subst (subLift (argSub (.var 0)))=R := by
      calc
        _=R.subst NTerm.var := by
          apply Formula.subst_congr
          intro n hn
          have h:=hR n hn
          have hc : n=0 ∨ n=1 := by omega
          rcases hc with rfl|rfl <;> rfl
        _=R := Formula.subst_var R
    change StandardProof B truth [(Formula.disj (.ex (.conj R (.row i (.var 0) false))) (.row i (.var 0) true)).at (.var 0)] at d'
    simp only [Formula.at,Formula.subst,he] at d'
    change StandardProof B truth [Formula.disj (.ex Q) A] at d'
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

#print axioms excludeRelationBad
#print axioms relationInaccessible
#print axioms relationLeastChild
end ParameterFreeReaders.Buchholz.ID.ND
