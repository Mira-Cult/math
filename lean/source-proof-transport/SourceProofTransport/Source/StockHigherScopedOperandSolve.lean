import SourceProofTransport.Source.StockHigherScopedOperand
import SourceProofTransport.Source.StockExtUniformRecursive

/-! Complete literal result of one finite-sort descriptor from the
existing proof-only recursive solver. The historical batched scheduler
is a separate equation, not inferred from this theorem. -/
namespace StockHigherScopedOperandSolve
open Z3Source RichGentzen RichGentzen.Signed StockSealedRelationTermSelf
open StockHigherScopedOperand

theorem solveOne {k : Nat} {r : Request} (hk : 1 < k)
    (grade : r.sort.level < k) (wf : well k r.roof = true) (typed : Code k r) :
    ∃ u, solve k r = some u ∧ u.audit k r.roof = true := by
  cases s : r.sort with
  | nat =>
    obtain ⟨u,Q⟩ := zero hk s wf typed
    have n : r.sort.level + 1 = 1 := by rw [s]; rfl
    refine ⟨u,?_,Q.checked⟩
    change solveFuel k (r.sort.level+1) r = some u
    rw [n]
    simp [solveFuel,Q.material,fill,Q.checked,bind,Option.bind]
  | set t =>
    exact StockExtUniformRecursive.solveCode k (r.sort.level+1) hk grade (Nat.lt_succ_self _) wf (higher s typed)

end StockHigherScopedOperandSolve
