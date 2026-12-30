import FiniteOrderCollapsing.Examples.Worked.PolyTrace
namespace PolyTrace
open FiniteTrace FlatBH.GeneralProof LazyMajorant

def event : Shadow → Option String
  | .eval .draw _ _ _ _ => some "ask"
  | .call f x _ r _ _ =>
    let o := openCall f x.major r
    match o.fn with
    | .num n => some s!"number {n} applied to step function"
    | .iter n _ => some s!"iterate {n} times"
    | _ => none
  | .ret _ (.more total j _ _ _ _ _) => some s!"iterator {j}/{total}"
  | .ret _ .done => some "return"
  | _ => none

def showCode (t : Option OrdinalCode) : String :=
  match t, t.bind LeastClassDemo.markerSummary with
  | some (.psi _ xs), some (path,_) =>
    let supports := xs.map fun (u : OrdinalCode) => match u with
      | .natural n => toString n
      | .psi .. => "ψ(…)"
    s!"ψ(L_{path}; [{String.intercalate ", " supports}])"
  | some (.natural n), _ => toString n
  | _, _ => "none"

def mainReport : IO Unit := do
  let ss := states 2 1000
  for (i,s) in ss.zipIdx.map (fun (s,i) => (i,s)) do
    if let some e := event s then
      IO.println s!"{i} | {e} | {showCode (mark s)}"

#eval mainReport
end PolyTrace

