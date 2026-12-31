import ParameterFreeReaders.FormulaRenaming

namespace ParameterFreeReaders.ObjectID

/-- A unary predicate template: register 0 is its argument and
remaining registers are parameters. Insert it into a context with
k fresh local registers, using register v as the argument. -/
def unaryMap (k v : Nat) : Nat → Nat
  | 0 => v
  | i+1 => i+k

def unaryAt (P : Formula) (k v : Nat) : Formula := P.rename (unaryMap k v)

theorem unaryAtRename (P : Formula) (r : Nat → Nat) {k v l w : Nat}
    (h : r v=w) (hp : ∀ i, r (i+k)=i+l) :
    (unaryAt P k v).rename r=unaryAt P l w := by
  unfold unaryAt
  rw [Formula.rename_comp]
  congr 1
  funext i
  cases i with
  | zero => exact h
  | succ i => exact hp i

theorem unaryAtShift (P : Formula) (k v : Nat) :
    (unaryAt P k v).shift=unaryAt P (k+1) (v+1) :=
  unaryAtRename P Nat.succ rfl (fun i => by omega)

theorem unaryAtInst (P : Formula) (k v j : Nat) :
    (unaryAt P (k+1) v).inst j=unaryAt P k (instRen j v) := by
  unfold Formula.inst
  apply unaryAtRename
  · rfl
  · intro i
    change instRen j ((i+k)+1)=i+k
    rfl

theorem unaryAtSubst (P : Formula) (s : Nat → Argument) {k v l w : Nat}
    (h : s v=.var w) (hp : ∀ i, s (i+k)=.var (i+l)) :
    (unaryAt P k v).subst s=unaryAt P l w := by
  unfold unaryAt
  rw [Formula.substRename]
  have he : s ∘ unaryMap k v=fun i => .var (unaryMap l w i) := by
    funext i
    cases i with
    | zero => exact h
    | succ i => exact hp i
  rw [he,Formula.substVar]

theorem unaryAtUnderNumeral (P : Formula) (k n : Nat) (hk : 0<k) :
    (unaryAt P (k+1) 0).subst (liftArgSub (numeralSub n))=unaryAt P k 0 := by
  apply unaryAtSubst
  · rfl
  · intro i
    cases k with
    | zero => omega
    | succ k =>
      change (liftArgSub (numeralSub n)) ((i+k+1)+1)=.var (i+k+1)
      rfl

end ParameterFreeReaders.ObjectID
