import ParameterFreeReadersCoding.NestedPriorPrograms

namespace ParameterFreeReaders.ObjectID

def allRowsClause (i : Nat) : Formula :=
  .imp (OAtom i (.var 0)) (rowAtom i (.var 0))

def allRowsProjection (grade i : Nat) : (m : Nat) → i<m →
    RowProgram grade (subset (allRowsConclusion m) (allRowsClause i))
  | 0,hi => False.elim (by omega)
  | n+1,hi =>
    if he : i=n then by
      subst i
      exact RowProgram.conjRightSub grade (allRowsConclusion n) (allRowsClause n)
    else
      RowProgram.subsetTrans grade (allRowsConclusion (n+1)) (allRowsConclusion n) (allRowsClause i)
        (RowProgram.conjLeftSub grade (allRowsConclusion n) (allRowsClause n))
        (allRowsProjection grade i n (by omega))

def priorPrefix (grade i : Nat) : (m : Nat) → i≤m →
    RowProgram grade (subset (priorRows m) (priorRows i))
  | 0,hi => by
    have he : i=0 := by omega
    subst i
    exact RowProgram.logic (.allI (.impI (.hyp 0 rfl)))
  | n+1,hi =>
    if he : i=n+1 then by
      subst i
      exact RowProgram.logic (.allI (.impI (.hyp 0 rfl)))
    else
      RowProgram.subsetTrans grade (priorRows (n+1)) (priorRows n) (priorRows i)
        (RowProgram.conjLeftSub grade (priorRows n) (priorClause n))
        (priorPrefix grade i n (by omega))

theorem shiftedSpecializeOne (k v : Nat) :
    shiftedSpecializeMap k [v]=unaryMap k v := by
  funext j
  cases j with
  | zero => rfl
  | succ j => exact shiftedSpecializeAbove k [v] j

namespace ScopedProof

def subsetAt {Γ A B k} (v : Nat) (hv : v<k)
    (h : ScopedProof Γ (shiftedFormula k (subset A B)) k) :
    ScopedProof Γ (.imp (unaryAt A k v) (unaryAt B k v)) k := by
  have h' := specializeShifted [v] (by simpa) h
  rw [shiftedSpecializeOne] at h'
  exact h'

def belowNatUse {Γ Q k t : _} (u : Nat) (hu : u<k)
    (h : ScopedProof Γ (unaryAt (belowNat Q) k t) k) :
    ScopedProof Γ (.imp (natLTAtom (.var u) (.var t)) (unaryAt Q k u)) k := by
  have he : unaryAt (belowNat Q) k t =
      .all (.imp (natLTAtom (.var 0) (.var (t+1))) (unaryAt Q (k+1) 0)) := by
    unfold unaryAt belowNat
    simp only [Formula.rename]
    have hp : (Q.rename (unaryMap 2 0)).rename (liftRen (unaryMap k t)) =
        Q.rename (unaryMap (k+1) 0) :=
      unaryAtRename Q _ rfl (fun i => by rfl)
    change (unaryAt Q 2 0).rename (liftRen (unaryMap k t))=Q.rename (unaryMap (k+1) 0) at hp
    rw [hp]
    rfl
  rw [he] at h
  have h' := allE u hu h
  change ScopedProof Γ (.imp ((natLTAtom (.var 0) (.var (t+1))).inst u)
    ((unaryAt Q (k+1) 0).inst u)) k at h'
  rw [unaryAtInst] at h'
  exact h'

end ScopedProof

#print axioms allRowsProjection
#print axioms priorPrefix
#print axioms ScopedProof.belowNatUse

end ParameterFreeReaders.ObjectID
