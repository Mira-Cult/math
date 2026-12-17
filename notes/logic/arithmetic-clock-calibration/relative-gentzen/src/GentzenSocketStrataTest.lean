import GentzenSocketStrata
import GentzenSocketCheckMix

/-! The staged strategy on two distinct instantiations of the same universal slot. -/
namespace Gentzen.Reducer.Mix
open Z3Source
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 1200000
set_option pp.proofs false

namespace Twice
open Gentzen.Reducer.Examples
open Gentzen.Socket.Spine

theorem stagedSpent :
    infer Ctx.z3 (staged closedOK).out.code = some ⟨[],[stmt]⟩ ∧
    Strategy.toll (staged closedOK).out.code = 0 ∧
    ((staged closedOK).receipt.word.map Action.price).sum ≤ stagedBudget full := by
  rw [Strategy.empty]
  exact stratified closedOK

/-- The outer class opening is now processed first, unlike the eager
    strategy. Neither order licenses conflating raw address traces. -/
theorem bounds : levels core = 2 ∧ levels full = 6 := by decide

#guard decide (args (staged localOK).receipt.word = [r 1,r 0])
#guard decide (args (staged closedOK).receipt.word = [cls,r 1,r 0])
#guard ((staged localOK).receipt.charge,(staged closedOK).receipt.charge) == (1114,5682)
#guard ((staged localOK).receipt.word.length,(staged closedOK).receipt.word.length) == (153,349)
#guard (cuts core,cuts (staged localOK).out.code,cuts full,cuts (staged closedOK).out.code) == (1,0,2,1)

end Twice

end Gentzen.Reducer.Mix

#print axioms Gentzen.Reducer.Mix.Twice.stagedSpent

#print axioms Gentzen.Reducer.Mix.Twice.bounds
