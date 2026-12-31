import OrderFormationFast
import OrdinalAnalysisAdaptersAggregate436.Syntax

/-! Inspect the original root's enormous type pool without allocating it.
This is exact random access and bounded rule enumeration, not full stage synthesis. -/
open NativeLongAsk NativeLongAsk.OrderFormation
#eval (List.range 7).map (fun b=>fitsFast 0 b root)
#eval poolSize 0 6 6
#eval poolAt 0 6 6 (poolSize 0 6 6 / 2)
#eval (checkedRawSlice 0 6 root 0 30).map Subtype.val
#eval rawAt 0 6 root (poolSize 0 6 6 / 2)
#eval (List.range 500).all (fun i=>rawAt 0 1 ⟨[.star],[I],I⟩ i == (rawAlternatives 0 1 ⟨[.star],[I],I⟩)[i]?)
