import ParameterFreeReaders.BuchholzIDLeastChild
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.ND
variable {B : Bank} {truth : Nat→List Nat→Bool}

def badChildAt (i r : Nat) (y x : NTerm) : Formula :=
 .conj (.arith r [y,x] true) (.row i y false)

def minBadChild (i r lt : Nat) (y x : NTerm) : Formula :=
 .conj (.all (.disj (.arith lt [.var 0,y.rename Nat.succ] false)
    (badChildAt i r (.var 0) (x.rename Nat.succ)).neg)) (badChildAt i r y x)

/-- If u<v, they cannot both be least bad children of x. -/
def leastConflict (i r lt : Nat) (u v x : NTerm) :
    StandardProof B truth [(minBadChild i r lt u x).neg,(minBadChild i r lt v x).neg,
      .arith lt [u,v] false] := by
  let A := badChildAt i r u x
  let L := Formula.arith lt [u,v] true
  let Γ : Sequent := [A.neg,L.neg]
  have d : StandardProof B truth ((minBadChild i r lt v x).neg::Γ) := by
    unfold minBadChild
    simp only [Formula.neg,Formula.neg_neg]
    apply StandardProof.disj _ _ _ false
    apply StandardProof.ex _ _ u
    -- exact shift and substitution at u
    have hx : (v.rename Nat.succ).subst (argSub u)=v := by
      cases v <;> rfl
    have hy : (x.rename Nat.succ).subst (argSub u)=x := by
      cases x <;> rfl
    simp only [Formula.at,Formula.subst,List.map_cons,List.map_nil,hx,
      badChildAt,hy]
    -- var 0 substitution reduces definitionally.
    change StandardProof B truth (.conj L A::Γ)
    apply StandardProof.conj
    · exact .weaken (by simp [Sequent.Sub,Γ]) (.identity L)
    · exact .weaken (by simp [Sequent.Sub,Γ]) (.identity A)
  have d' : StandardProof B truth (A.neg::(minBadChild i r lt v x).neg::L.neg::[]) :=
    .weaken (by simp [Sequent.Sub,Γ]) d
  unfold minBadChild at ⊢
  simp only [Formula.neg,Formula.neg_neg]
  apply StandardProof.disj _ _ _ true
  exact d'

/-- Literal uniqueness, with no choice or semantic interpretation of
row predicates. Truth of ordinary natural trichotomy is the sole
arithmetic leaf. -/
def leastChildUnique (i r lt eq : Nat) (u v x : NTerm)
    (hLt : ∀ y x,truth lt [y,x]=true ↔ y<x)
    (hEq : ∀ y x,truth eq [y,x]=true ↔ y=x) :
    StandardProof B truth [(minBadChild i r lt u x).neg,(minBadChild i r lt v x).neg,
      .arith eq [u,v] true] := by
  let Γ : Sequent := [(minBadChild i r lt u x).neg,(minBadChild i r lt v x).neg,.arith eq [u,v] true]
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
    · exact .weaken (by simp [Sequent.Sub,Γ,L,M,Formula.neg]) (leastConflict i r lt v u x)
  · exact .weaken (by simp [Sequent.Sub,Γ,L,Formula.neg]) (leastConflict i r lt u v x)
#print axioms leastChildUnique
end ParameterFreeReaders.Buchholz.ID.ND
