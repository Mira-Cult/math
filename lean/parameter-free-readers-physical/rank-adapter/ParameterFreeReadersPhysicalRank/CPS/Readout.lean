import GradedClocks.Realization.CPS.Simulation
import ParameterFreeReadersPhysicalRank.CPS.Stream
import ParameterFreeReadersRank.VeblenWitness.OrdinalReadout
namespace ParameterFreeReaders.VeblenWitness
open Aperture Aperture.Pure Aperture.Pure.LazyCPS
open ParameterFreeReaders.Stream
set_option autoImplicit false

theorem endIndexEq (t : Tree Nat) (g : Nat→Nat) (q : Nat) :
    LazyCPS.endIndex t g q=treeEnd t g q := by
  induction t generalizing q with
  | leaf=>rfl
  | node f ih=>exact ih (g q) (q+1)

theorem actualQueryFromRuns {m : Pure.T} {t : Tree Nat} {target : Tree Nat}
    (obs : Sees m t)
    (all : ∀ g, Trace g m 0 .z (treeEnd target g 0)) : t=target := by
  apply queryTreeExt
  intro g
  have he := (all g).finalEnd obs
  rw [endIndexEq,treeEndCount,treeEndCount] at he
  simpa using he

theorem sourcePureTrace {g : Nat→Nat} {b : ParameterFreeReaders.Term}
    {q r : Nat} {v : ParameterFreeReaders.Value}
    (h : Eval recurringOp g b [] q v r) :
    Trace g (code (elaborate b) Pure.T.var (.lam .z)) q .z r := by
  obtain ⟨w,hw,_⟩:=streamElaborate h BValue.free id
    (by intro i v e; simp at e)
  exact simulateSeed hw

theorem gammaCPSSees {t : Tree Nat}
    (obs : Sees (code (elaborate gammaProgram.term) Pure.T.var (.lam .z)) t) :
    t=gammaShape.queryTree := by
  apply actualQueryFromRuns obs
  intro g
  rw [abstractEnd gammaShape]
  exact sourcePureTrace (gammaProgramEval g 0)

theorem gammaSuccCPSSees {t : Tree Nat}
    (obs : Sees (code (elaborate gammaSuccProgram.term) Pure.T.var (.lam .z)) t) :
    t=(OShape.succ gammaShape).queryTree := by
  apply actualQueryFromRuns obs
  intro g
  rw [abstractEnd (.succ gammaShape)]
  exact sourcePureTrace (gammaSuccProgramEval g 0)

#print axioms actualQueryFromRuns
#print axioms sourcePureTrace
#print axioms gammaCPSSees
#print axioms gammaSuccCPSSees
end ParameterFreeReaders.VeblenWitness
