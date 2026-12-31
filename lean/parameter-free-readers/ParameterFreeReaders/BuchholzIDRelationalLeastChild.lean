import ParameterFreeReaders.BuchholzIDRelationalAccessibility
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.ND
variable {B : Bank} {truth : Nat→List Nat→Bool}

theorem relAtSubst (R : Formula) (hR : ∀ n∈R.free,n<2) (x y : NTerm) (σ : Nat→NTerm) :
    (relAt R y x).subst σ=relAt R (y.subst σ) (x.subst σ) := by
  unfold relAt
  rw [Formula.subst_comp]
  apply Formula.subst_congr
  intro n hn
  have h:=hR n hn
  have hc : n=0 ∨ n=1 := by omega
  rcases hc with rfl|rfl <;> rfl

def badRelAt (i : Nat) (R : Formula) (y x : NTerm) : Formula :=
  .conj (relAt R y x) (.row i y false)

theorem badRelSubst (i : Nat) (R : Formula) (hR : ∀ n∈R.free,n<2) (x y : NTerm) (σ : Nat→NTerm) :
    (badRelAt i R y x).subst σ=badRelAt i R (y.subst σ) (x.subst σ) := by
  simp only [badRelAt,Formula.subst,relAtSubst _ hR]

def minRelBad (i lt : Nat) (R : Formula) (y x : NTerm) : Formula :=
  .conj (.all (.disj (.arith lt [.var 0,y.rename Nat.succ] false)
    (badRelAt i R (.var 0) (x.rename Nat.succ)).neg)) (badRelAt i R y x)

theorem minRelBadSubst (i lt : Nat) (R : Formula) (hR : ∀ n∈R.free,n<2)
    (x y : NTerm) (σ : Nat→NTerm) :
    (minRelBad i lt R y x).subst σ=minRelBad i lt R (y.subst σ) (x.subst σ) := by
  simp only [minRelBad, Formula.subst,Formula.neg_subst,List.map_cons,List.map_nil,badRelSubst _ _ hR,renameShiftSub]
  rfl

/-- Uniqueness of least missing relative child, from literal
numeric trichotomy plus only the selected relative-child predicates. -/
def leastRelConflict (i lt : Nat) (R : Formula) (hR : ∀ n∈R.free,n<2) (u v x : NTerm) :
    StandardProof B truth [(minRelBad i lt R u x).neg,(minRelBad i lt R v x).neg,.arith lt [u,v] false] := by
  let A := badRelAt i R u x
  let L := Formula.arith lt [u,v] true
  let Γ : Sequent := [A.neg,L.neg]
  have d : StandardProof B truth ((minRelBad i lt R v x).neg::Γ) := by
    unfold minRelBad
    simp only [Formula.neg,Formula.neg_neg]
    apply StandardProof.disj _ _ _ false
    apply StandardProof.ex _ _ u
    have hx : (v.rename Nat.succ).subst (argSub u)=v := by cases v <;> rfl
    have hy : (x.rename Nat.succ).subst (argSub u)=x := by cases x <;> rfl
    simp only [Formula.at,Formula.subst,List.map_cons,List.map_nil,hx,badRelSubst _ _ hR,hy]
    change StandardProof B truth (.conj L A::Γ)
    apply StandardProof.conj
    · exact .weaken (by simp [Sequent.Sub,Γ]) (.identity L)
    · exact .weaken (by simp [Sequent.Sub,Γ]) (.identity A)
  have d' : StandardProof B truth (A.neg::(minRelBad i lt R v x).neg::L.neg::[]) :=
    .weaken (by simp [Sequent.Sub,Γ]) d
  unfold minRelBad at ⊢
  simp only [Formula.neg,Formula.neg_neg]
  apply StandardProof.disj _ _ _ true
  simpa only [minRelBad,Formula.neg,Formula.neg_neg,↓reduceIte,A,L,Bool.not_true] using d'

def leastRelUnique (i lt eq : Nat) (R : Formula) (hR : ∀ n∈R.free,n<2) (u v x : NTerm)
    (hLt : ∀ y x,truth lt [y,x]=true ↔ y<x)
    (hEq : ∀ y x,truth eq [y,x]=true ↔ y=x) :
    StandardProof B truth [(minRelBad i lt R u x).neg,(minRelBad i lt R v x).neg,
      .arith eq [u,v] true] := by
  let Γ : Sequent := [(minRelBad i lt R u x).neg,(minRelBad i lt R v x).neg,.arith eq [u,v] true]
  let L := Formula.arith lt [u,v] true
  let M := Formula.arith lt [v,u] true
  apply StandardProof.cut Γ L
  · apply StandardProof.cut _ M
    · let A : Sequent := [M,L,.arith eq [u,v] true]
      have d : StandardProof B truth A := by
        apply StandardProof.arithmeticClause
        · intro p hp; simp [A] at hp; rcases hp with rfl|rfl|rfl <;> trivial
        · intro env
          by_cases h : u.eval env<v.eval env
          · exact ⟨lt,[u,v],true,by simp [A,L],(hLt _ _).mpr h⟩
          · by_cases h' : v.eval env<u.eval env
            · exact ⟨lt,[v,u],true,by simp [A,M],(hLt _ _).mpr h'⟩
            · exact ⟨eq,[u,v],true,by simp [A],(hEq _ _).mpr (by change u.eval env=v.eval env; omega)⟩
      exact .weaken (by simp [Sequent.Sub,A,Γ]) d
    · exact .weaken (by simp [Sequent.Sub,Γ,L,M,Formula.neg]) (leastRelConflict i lt R hR v u x)
  · exact .weaken (by simp [Sequent.Sub,Γ,L,Formula.neg]) (leastRelConflict i lt R hR u v x)

#print axioms minRelBadSubst
#print axioms leastRelUnique
end ParameterFreeReaders.Buchholz.ID.ND

namespace ParameterFreeReaders.Buchholz.ID.ND
variable {B : Bank} {truth : Nat→List Nat→Bool}

theorem relAtVar (R : Formula) (hR : ∀ n∈R.free,n<2) :
    relAt R (.var 0) (.var 1)=R := by
  unfold relAt
  calc
    _=R.subst NTerm.var := by
      apply Formula.subst_congr
      intro n hn
      have h:=hR n hn
      have hc : n=0 ∨ n=1 := by omega
      rcases hc with rfl|rfl <;> rfl
    _=R := Formula.subst_var R

theorem leastRelTemplate (i lt : Nat) (R : Formula) (hR : ∀ n∈R.free,n<2) :
    leastWitness lt (relationBadChild i R)=.ex (minRelBad i lt R (.var 0) (.var 1)) := by
  unfold leastWitness relationBadChild minRelBad badRelAt
  rw [relAtVar _ hR]
  have he : R.shiftParams=relAt R (.var 0) (.var 2) := by
    unfold Formula.shiftParams relAt
    rw [Formula.rename_as_subst]
    apply Formula.subst_congr
    intro n hn
    have h:=hR n hn
    have hc : n=0 ∨ n=1 := by omega
    rcases hc with rfl|rfl <;> rfl
  change Formula.ex (.conj (.all (.disj (.arith lt [.var 0,.var 1] false)
    ((Formula.conj R (.row i (.var 0) false)).shiftParams).neg)) (.conj R (.row i (.var 0) false))) =
      Formula.ex (.conj (.all (.disj (.arith lt [.var 0,.var 1] false)
        (Formula.conj (relAt R (.var 0) (.var 2)) (.row i (.var 0) false)).neg)) (.conj R (.row i (.var 0) false)))
  rw [←he]
  rfl

/-- A relative row nonmember has an actual least missing child.
The target formula is fully instantiated at an arbitrary number term. -/
def leastRelAt (i j lt eq : Nat) (R : Formula)
    (hB : B.operator i=relationOperator i R) (hi : i<B.operators.length)
    (hR : ∀ n∈R.free,n<2)
    (hN : B.operator j=accessibilityOperatorAt j lt) (hj : j<B.operators.length)
    (hLt : ∀ y x,truth lt [y,x]=true ↔ y<x)
    (hEq : ∀ y x,truth eq [y,x]=true ↔ y=x) (x : NTerm) :
    StandardProof B truth [.disj (.ex (minRelBad i lt R (.var 0) (x.rename Nat.succ))) (.row i x true)] := by
  have d:=relationLeastChild (truth:=truth) i j lt eq R hB hi hR hN hj hLt hEq
  rw [leastRelTemplate _ _ _ hR] at d
  have d':=universalApply [] _ x d
  simp only [Formula.at,Formula.subst,minRelBadSubst _ _ _ hR] at d'
  exact d' 

#print axioms leastRelTemplate
#print axioms leastRelAt
end ParameterFreeReaders.Buchholz.ID.ND
