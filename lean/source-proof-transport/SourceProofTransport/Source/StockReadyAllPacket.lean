import SourceProofTransport.Source.StockReadyAll
namespace StockReadyAll
open StockIndexedCutTree (Frame)

def Env.packet {k : Nat} {C F : Frame} : Env k C F → List (CellInput k C)
  | .nil => []
  | @Env.cons _ _ _ r v g => .held r v :: g.packet

@[simp] theorem checkVector_packet {k : Nat} {C F : Frame} (g : Env k C F) :
    checkVector F g.packet = some g := by
  cases g with
  | nil => rfl
  | cons a g =>
      simp [Env.packet,checkVector,CellInput.header,CellInput.check,checkVector_packet g]
termination_by structural g

theorem readyExec_packet {k : Nat} {C F : Frame} (p : SourceTree k F) (g : Env k C F) :
    readyExec p g.packet = some (.exec p g) := by simp [readyExec]

theorem kickoff_checked {k : Nat} {F : Frame} (p : SourceTree k F) :
    readyExec p (Env.seed F).packet = some (kickoff p) :=
  readyExec_packet p (Env.seed F)

end StockReadyAll
