import SourceProofTransport.Lazy.StockLazyUnifiedMode

set_option warningAsError true

namespace StockLazyModeFoil
open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyShellLocal StockLazyUnified StockLazyLogicalPlan.Smoke

def inner : Pf := .cut A (.wkR A idA) (.wkL A idA)
def root : Root := ⟨base,.negR inner⟩
def header : Z3Source.Seq := ⟨[],[.neg A,A]⟩
def launch := rootHandle root header rfl (by decide)

def one {C : Frame} (t : Cmd root 2 C) : Option (Cmd root 2 C) :=
  match StockLazyUnifiedMode.next (by decide) t with
  | .go j => some j
  | _ => none

/-- The actual ordinary source NegR installs posOut before its original
Cut. Same compiler and same initial neutral capture; this refutes any
claim that source seeding alone preserves narrowing. -/
def observed : Option (Site × Bool) := do
  let x ← one (.source launch (StockReadyAll.Env.seed _))
  let y ← one x
  let z ← one y
  match StockLazyUnifiedMode.next (by decide) z with
  | .held (some .cut) .ambientCut path (.source h g) =>
    if h.source.path = path then
      some (path,(StockLazyUnifiedMode.narrow (R:=root) g).isNone)
    else none
  | _ => none

set_option maxHeartbeats 1600000 in
theorem originalReachableIncompatibleCut : observed = some ([0],true) := by decide

end StockLazyModeFoil
