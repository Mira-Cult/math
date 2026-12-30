import FiniteOrderCollapsing.Examples.Worked.PolyCheck

/-! Two finite reply scripts branch at the first actual query. The entire live
trace on both branches is compared against the same literal lazy endpoint. -/
namespace PolyTrace
open FiniteTrace FlatBH.GeneralProof LazyMajorant

def isDraw : Shadow → Bool
  | .eval .draw _ _ _ _ => true
  | _ => false

/-- Consume a reply only at a draw. After the script, use reply 2. -/
def drive : Nat → List Nat → Shadow → List Shadow
  | 0, _, s => [s]
  | n+1, replies, s =>
    let reply := if isDraw s then replies.headD 2 else 2
    let rest := if isDraw s then replies.drop 1 else replies
    s :: match sourceStep reply s with
      | none => []
      | some t => drive n rest t

def branch (replies : List Nat) := drive 1000 replies (Shadow.start program)

def checkBranch (replies : List Nat) : Nat × Bool × Bool × Bool × Bool :=
  let ss := branch replies
  let ts := ss.map mark
  (ss.length,
   ss.getLast?.any (fun s => match s with | .ret _ .done => true | _ => false),
   ts.all (fun x => x.any (ordinalValid 1)),
   pairChecks ts,
   ts.all (fun x => x.any (fun t => ordinalCompare t (.psi (.endpoint op) []) == .lt)))

def sameMarker : Option OrdinalCode → Option OrdinalCode → Bool
  | some a, some b => ordinalCompare a b == .eq
  | _, _ => false

def sharedPrefix : List (Option OrdinalCode) → List (Option OrdinalCode) → Nat
  | a::as, b::bs => if sameMarker a b then 1 + sharedPrefix as bs else 0
  | _, _ => 0

#eval checkBranch [1,2]
#eval checkBranch [2,1]
#eval sharedPrefix ((branch [1,2]).map mark) ((branch [2,1]).map mark)
#eval (branch [1,2]).findIdx isDraw
#eval (branch [2,1]).findIdx isDraw
end PolyTrace
