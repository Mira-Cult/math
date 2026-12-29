import SourceProofTransport.Source.StockExtSymbolic
import SourceProofTransport.Source.StockEqSubstRealClass

/-! Private unrun bottom-up batch solving over finite sealed relation data.
No recursion on a generated proof, no host-supplied subsolver. -/
namespace StockRelationBuckets
open Z3Source RichGentzen RichGentzen.Signed
open StockSealedRelation

deriving instance DecidableEq for StockSealedRelation.Desc
deriving instance DecidableEq for StockSealedRelation.Request

structure Job where
  id : Nat
  request : Request

structure Cell where
  owner : Job
  code : Sketch
  children : List Job

structure Done where
  job : Job
  tree : Tree

structure Agenda where
  next : Nat
  pending : List (List Job)
  sealed : List (List Cell)

def put {α : Type} (i : Nat) (a : α) : List α → Option (List α)
  | [] => none
  | x::xs =>
    match i with
    | 0 => some (a::xs)
    | j+1 => (put j a xs).map (x :: ·)

def push {α : Type} (i : Nat) (a : α) (xs : List (List α)) : Option (List (List α)) := do
  let l ← xs[i]?
  put i (l ++ [a]) xs

def collect (parentRank : Nat) (C : Br) : Sketch → Option (List Request)
  | .ready _ => some []
  | .hole r =>
    if C = r.roof ∧ r.sort.level < parentRank then some [r] else none
  | .notT a p => collect parentRank (neg a::C) p
  | .notF a p => collect parentRank (pos a::C) p
  | .andT a b p => collect parentRank (pos a::pos b::C) p
  | .andF a b p q => do
    let l ← collect parentRank (neg a::C) p
    let r ← collect parentRank (neg b::C) q
    return l ++ r
  | .allT _ a t p => collect parentRank (pos (E.plug t 0 a)::C) p
  | .fresh s a n p => collect parentRank (neg (E.plug (.p s n) 0 a)::C) p

def allocate (A : Agenda) (r : Request) : Option (Agenda × Job) := do
  let j := Job.mk A.next r
  let P ← push r.sort.level j A.pending
  return ({A with next := A.next+1,pending := P},j)

def allocAll (A : Agenda) (rs : List Request) : Option (Agenda × List Job) :=
  match rs with
  | [] => some (A,[])
  | h::t => do
    let (B,j) ← allocate A h
    let (D,jt) ← allocAll B t
    return (D,j::jt)

def prepareOne (k rank : Nat) (A : Agenda) (j : Job) : Option Agenda := do
  if j.request.sort.level ≠ rank then none else
  let s ← prepare k j.request
  let rs ← collect rank j.request.roof s
  let (B,slots) ← allocAll A rs
  let Q ← push rank (Cell.mk j s slots) B.sealed
  return {B with sealed := Q}

def prepareRank (k rank : Nat) (A : Agenda) : Option Agenda := do
  let old ← A.pending[rank]?
  let P ← put rank [] A.pending
  old.foldlM (prepareOne k rank) {A with pending := P}

def descending (k : Nat) (ranks : Nat) (A : Agenda) : Option Agenda :=
  match ranks with
  | 0 => some A
  | r+1 => do
    let B ← prepareRank k r A
    descending k r B

def lookup (id : Nat) (D : List Done) : Option Done :=
  D.find? (fun d => d.job.id == id)

-- The accumulator is the already allocated child-occurrence vector.
-- Its consumption order is exactly the preorder of literal holes.
def fillPinned (D : List Done) (parentRank : Nat) (C : Br)
    (code : Sketch) (ids : List Job) : Option (Tree × List Job) :=
  match code with
  | .ready p => some (p,ids)
  | .hole r => do
    let j::rest := ids | none
    let d ← lookup j.id D
    if C = r.roof ∧ r.sort.level < parentRank ∧
        j.request = r ∧ d.job.request = r then
      some (d.tree,rest)
    else none
  | .notT a p => do
    let (t,rest) ← fillPinned D parentRank (neg a::C) p ids
    return (.notT a t,rest)
  | .notF a p => do
    let (t,rest) ← fillPinned D parentRank (pos a::C) p ids
    return (.notF a t,rest)
  | .andT a b p => do
    let (t,rest) ← fillPinned D parentRank (pos a::pos b::C) p ids
    return (.andT a b t,rest)
  | .andF a b p q => do
    let (l,rest) ← fillPinned D parentRank (neg a::C) p ids
    let (r,final) ← fillPinned D parentRank (neg b::C) q rest
    return (.andF a b l r,final)
  | .allT s a t p => do
    let (u,rest) ← fillPinned D parentRank (pos (E.plug t 0 a)::C) p ids
    return (.allT s a t u,rest)
  | .fresh s a n p => do
    let (t,rest) ← fillPinned D parentRank (neg (E.plug (.p s n) 0 a)::C) p ids
    return (.fresh s a n t,rest)
termination_by structural code

def solveOne (k rank : Nat) (old : List Done) (c : Cell) : Option (List Done) := do
  let r := c.owner.request
  if decide (r.sort.level ≠ rank) || (lookup c.owner.id old).isSome then none else
  let (p,[]) ← fillPinned old rank r.roof c.code c.children | none
  if p.audit k r.roof then some (⟨c.owner,p⟩::old) else none

def rising (k : Nat) (bs : List (List Cell)) (rank : Nat)
    (D : List Done) : Option (List Done) :=
  match bs with
  | [] => some D
  | h::t => do
    let old ← h.foldlM (solveOne k rank) D
    rising k t (rank+1) old

def dispatch (k ranks : Nat) (roots : List Request) : Option (List Done × List Job) := do
  let A : Agenda := ⟨0,List.replicate ranks [],List.replicate ranks []⟩
  let (B,ids) ← allocAll A roots
  let C ← descending k ranks B
  if !(C.pending.all List.isEmpty) then none else
  let D ← rising k C.sealed 0 []
  if D.length = C.next then some (D,ids) else none

def solveOneRoot (k : Nat) (r : Request) : Option Tree := do
  let (D,[j]) ← dispatch k (r.sort.level+1) [r] | none
  let d ← lookup j.id D
  return d.tree

def solveRootSketch (k rank : Nat) (C : Br) (code : Sketch) : Option Tree := do
  let rs ← collect rank C code
  let (D,ids) ← dispatch k rank rs
  let (p,[]) ← fillPinned D rank C code ids | none
  if p.audit k C then some p else none

/-- Exact frozen Real EqSubst as a Class method, with the individual
signed scopes already fixed by its inferred target bracket. -/
def frozenMove (C : Br) : Option Tree := do
  let x := names .real 0
  let y := names .real 1
  let Q := names .cls 0
  if !(atPort C 4 (pos (.ap Q x)) && atPort C 5 (neg (.ap Q y))) then none else
  let code ← move .real (.read Q Q 2) 0 x y (.read x y 3) false C
    (fun _ => some (.ready (.clash Q y)))
  solveRootSketch 3 2 C code

/-- Ext uses the same original literal axiom frames, but the one sealed
relation request is discharged through bottom-up rank buckets. -/
def extBucket (k : Nat) (elem : SortTy) (C : Br) : Option Tree := do
  let s := SortTy.set elem
  let j := s.level
  let raw := form (enter (enter names s) s) (StockExtSymbolic.body elem)
  let rawY := E.arr (E.guard s (.slot 0)) raw
  let rawX := E.arr (E.guard s (.slot 0)) (.all j rawY)
  let xn := bound C
  let x := E.p j xn
  let yy := E.plug x 1 rawY
  let gx := E.guard s x
  let v := E.all j yy
  let D := StockPALeavesSymbolicThree.rightF gx v (neg (E.arr gx v) :: C)
  let yn := bound D
  let y := E.p j yn
  let gy := E.guard s y
  let dg := diagonal elem x y
  let e := E.equality s x y
  let ie := E.arr dg e
  let F := StockPALeavesSymbolicThree.rightF gy ie (neg (E.arr gy ie) :: D)
  let full := StockPALeavesSymbolicThree.rightF dg e F
  let r : Request := ⟨s,.relation,.diagonal x y 10 1,full,0⟩
  let p ← solveOneRoot k r
  let I := StockPALeavesSymbolicThree.impF
  let out := Tree.fresh j rawX xn
    (I gx v (.fresh j yy yn (I gy ie (I dg e p))))
  if out.audit k C then some out else none

namespace Smoke

def nc : Ctx := [1,0]
def nx : Tm := .num (.var 0)
def nq : Seq := ⟨[],[.eq .nat nx nx]⟩
def nRoof := translate nc nq
def nr : Request := ⟨.nat,.relation,.natSelf (names .nat 0) 0,nRoof,1⟩
#guard infer nc (.eqRefl .nat nx) == some nq
#guard (solveOneRoot 2 nr).isSome
#guard !(solveOneRoot 2 {nr with negativePort := 0}).isSome

#guard (frozenMove StockEqSubstRealClass.Smoke.C).isSome
#guard !(frozenMove StockEqSubstRealClass.Smoke.revC).isSome
#guard (extBucket 2 .nat StockExtSymbolic.Smoke.C).isSome

-- No future/same-rank child can be inserted by hand.
#guard !(collect 0 nRoof (.hole nr)).isSome
-- Header equality alone cannot turn an unallocated child into a fill.
#guard !(fillPinned [] 1 nRoof (.hole nr) [⟨0,nr⟩]).isSome

end Smoke
end StockRelationBuckets
