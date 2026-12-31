import ParameterFreeReaders.ArithmeticRules

namespace ParameterFreeReaders.ObjectID
open RowRealizability RowReaders

/-- A relational equality transport instance, with the equality graph
explicit in the syntax. The chosen symbol/arity is supplied separately
by the numerical vocabulary. -/
def eqGraph (symbol tag : Nat) (x y : Argument) : Formula :=
  .atom symbol [.lit tag,x,y]

def equalityStatement (symbol tag : Nat) (Q : Formula) : Formula :=
  .all (.all (.imp (eqGraph symbol tag (.var 1) (.var 0))
    (.imp Q.shift (underY Q))))

def equalityTerm (Q : Formula) : Term :=
  .lam (.lam (.lam (.lam (.app Q.stabilityTerm
    (.lam (.app (.var 2) (.lam (.app (.var 1) (.var 2)))))))))

theorem equalityTermLevelTyped {m} (baseTy : Nat → Ty)
    (h : ∀ s, AtLevel m (baseTy s)) (symbol : Nat) (Q : Formula) :
    LevelTyped m [] (equalityTerm Q)
      (.arr .nat (.arr .nat (.arr (J (baseTy symbol))
        (.arr (Q.readerType (fun s => J (baseTy s))) (Q.readerType (fun s => J (baseTy s))))))) := by
  let N := natAtLevel m
  let E := J_atLevel (h symbol)
  let A := Q.readerTypeAtLevel (fun s => J (baseTy s)) (fun s => J_atLevel (h s))
  unfold equalityTerm
  apply LevelTyped.lam N
  apply LevelTyped.lam N
  apply LevelTyped.lam E
  apply LevelTyped.lam A
  apply LevelTyped.app ((Q.stabilityLevelTyped baseTy h).closedInContext _)
  apply LevelTyped.lam (arrowAtLevel A N)
  apply LevelTyped.app (.var rfl E)
  apply LevelTyped.lam (h symbol)
  exact .app (.var rfl (arrowAtLevel A N)) (.var rfl A)

theorem equalityStatementLevelTyped {m} (baseTy : Nat → Ty)
    (h : ∀ s, AtLevel m (baseTy s)) (symbol tag : Nat) (Q : Formula) :
    LevelTyped m [] (equalityTerm Q)
      ((equalityStatement symbol tag Q).readerType (fun s => J (baseTy s))) := by
  simp only [equalityStatement,Formula.readerType,eqGraph,Formula.shift,underY,Formula.readerTypeRename]
  exact equalityTermLevelTyped baseTy h symbol Q

theorem equalityStatementReal (op : Op) (R : Candidate) (A : AtomReal)
    (symbol tag : Nat) (Q : Formula) (ν : Nat → Nat)
    (he : ∀ i j v, A symbol [tag,i,j] v → i=j) :
    RealComp op ((equalityStatement symbol tag Q).real op R
      (fun s xs => J op R (A s xs)) ν) (equalityTerm Q) [] := by
  unfold equalityStatement equalityTerm Formula.real eqGraph
  apply evalNumLam
  intro i
  apply evalNumLam
  intro j
  simp only [Formula.real]
  rw [show Q.shift.real op R (fun s xs => J op R (A s xs)) (numExtend j (numExtend i ν))=
      Q.real op R (fun s xs => J op R (A s xs)) (numExtend i ν) from by
      unfold Formula.shift; rw [Formula.realRename]; rfl]
  rw [show (underY Q).real op R (fun s xs => J op R (A s xs)) (numExtend j (numExtend i ν))=
      Q.real op R (fun s xs => J op R (A s xs)) (numExtend j ν) from by
      unfold underY; rw [Formula.realRename]; congr 1; funext k; cases k <;> rfl]
  apply evalLam
  intro e hE
  apply evalLam
  intro a hA
  apply evalApp (Q.stabilityReal op R A (numExtend j ν) _)
  apply evalLam
  intro k hk
  apply evalApp (evalVar rfl hE)
  apply evalLam
  intro z hz
  have hij : i=j := he i j z hz
  subst j
  exact evalApp (evalVar rfl hk) (evalVar rfl hA)

#print axioms equalityStatementLevelTyped
#print axioms equalityStatementReal

end ParameterFreeReaders.ObjectID
