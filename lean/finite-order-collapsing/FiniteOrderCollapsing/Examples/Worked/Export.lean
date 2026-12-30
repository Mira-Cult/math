import FiniteOrderCollapsing.Examples.Worked.LeastClassDemo
open LeastClassDemo FlatBH.GeneralProof
def main : IO Unit := do
  IO.FS.writeFile "least-class-stock.pf.txt" (reprStr proof)
  IO.FS.writeFile "least-class-statement.fm.txt" (reprStr statement)
  IO.println "materialized raw Stock proof and its conclusion"

