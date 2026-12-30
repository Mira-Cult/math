import FiniteOrderCollapsing.Examples.Worked.PolyTrace

namespace PolyTrace
open FiniteTrace FlatBH.GeneralProof
def marked := (states 2 1000).map mark
def pairChecks : List (Option OrdinalCode) → Bool
  | some a :: some b :: xs => (ordinalCompare b a == .lt) && pairChecks (some b :: xs)
  | [some _] => true
  | _ => false
#eval marked.all (fun x => x.any (ordinalValid 1))
#eval pairChecks marked
#eval marked.all (fun x => x.any (fun t => ordinalCompare t (.psi (.endpoint op) []) == .lt))
end PolyTrace

