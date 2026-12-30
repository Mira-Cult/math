import FiniteOrderCollapsing.Examples.Worked.FullTrace
import FiniteOrderCollapsing.Examples.StagedCanaries
namespace PolyTrace
open FiniteTrace
open FlatBH.GeneralProof
abbrev d := StagedCanaries.exampleTyping 1 1 (by decide)
def program := StagedCanaries.closedExample
def op := OperatorCertificate.extract d
def states (reply fuel : Nat) := LazyMajorant.runShadow reply fuel (LazyMajorant.Shadow.start program)
def mark (s : LazyMajorant.Shadow) : Option OrdinalCode :=
  (LazyFlat.assign op (LazyMajorant.marker s)).map SingleBH.Surface.Term.decode
def audit (reply fuel : Nat) := LazyMajorant.auditPath program (states reply fuel)
def summary (reply fuel : Nat) := (states reply fuel).map fun s => (mark s).bind LeastClassDemo.markerSummary
#eval OperatorCertificate.actualGrade op
#eval (states 2 1000).length
#eval audit 2 1000
#eval (states 2 1000).getLast?.any (fun s => match s with | .ret _ .done => true | _ => false)
#eval (summary 2 1000).map (fun x => x.map Prod.snd)
#eval (summary 2 1000).take 20
end PolyTrace

