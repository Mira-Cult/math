import FiniteOrderCollapsing.Examples.Worked.LeastClassDemo
namespace LeastClassDemo
open FiniteTrace FlatBH.GeneralProof

def report (reply fuel : Nat) : Nat × Bool :=
  let states := run input reply fuel
  (states.length, (states.getLast?).any (fun s => match s with | .ret _ .done => true | _ => false))

def markerSummary (t : OrdinalCode) : Option (List Nat × Nat) :=
  match t with
  | .natural _ => none
  | .psi (.endpoint _) xs => some ([],xs.length)
  | .psi (.position p) xs =>
    some (p.path.map fun a => match a.tag with
      | .fixed i => i
      | .indices l => l.length, xs.length)

#eval report 2 1024
#eval LazyMajorant.auditPath (sourceProgram input) (run input 2 1024)
#eval (lazyTrace input 2 1024).map (fun t => t.bind markerSummary)

end LeastClassDemo

