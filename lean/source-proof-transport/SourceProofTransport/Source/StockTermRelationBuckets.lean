import SourceProofTransport.Source.StockSealedRelationTermSelf

/-! Private unrun data-only ordered rank buckets for the extended
descriptor repertoire. No externally supplied recursive leaf solver. -/
namespace StockTermRelationBuckets
open Z3Source RichGentzen RichGentzen.Signed StockSealedRelationTermSelf

def lineSame : Line → Line → Bool
  | .hyp x y,.hyp a b => decide (x = a ∧ y = b)
  | .refl x,.refl y | .addZ x,.addZ y | .mulZ x,.mulZ y => decide (x = y)
  | .sym d,.sym e | .succ d,.succ e => lineSame d e
  | .trans d e,.trans f g | .add d e,.add f g | .mul d e,.mul f g =>
      lineSame d f && lineSame e g
  | .inj x y d,.inj a b e => decide (x = a ∧ y = b) && lineSame d e
  | .addS x y,.addS a b | .mulS x y,.mulS a b => decide (x = a ∧ y = b)
  | _,_ => false

def listSame {α : Type} (same : α → α → Bool) : List α → List α → Bool
  | [],[] => true
  | x::xs,y::ys => same x y && listSame same xs ys
  | _,_ => false

def basisSame (d e : StockScopedLinkedNumber.Basis) : Bool :=
  decide (d.atSource = e.atSource ∧ d.port = e.port) && lineSame d.toTarget e.toTarget

def termSame (d e : NatTerm) : Bool :=
  decide (d.authored = e.authored ∧ d.values = e.values) && listSame basisSame d.basis e.basis

def descSame : Desc → Desc → Bool
  | .read x y i,.read a b j => decide (x = a ∧ y = b ∧ i = j)
  | .natSelf x i,.natSelf y j => decide (x = y ∧ i = j)
  | .natTermSelf x,.natTermSelf y => termSame x y
  | .natLink x y i j p,.natLink a b k l q =>
      decide (x = a ∧ y = b ∧ i = k ∧ j = l ∧ p = q)
  | .diagonal x y i j,.diagonal a b k l =>
      decide (x = a ∧ y = b ∧ i = k ∧ j = l)
  | .sym d,.sym e => descSame d e
  | .trans d e,.trans f g => descSame d f && descSame e g
  | _,_ => false

def sameRequest (a b : Request) : Bool :=
  decide (a.sort = b.sort ∧ a.mode = b.mode ∧ a.roof = b.roof ∧
    a.negativePort = b.negativePort) && descSame a.d b.d

structure Job where
  id : Nat
  request : Request

inductive Code where
  | nat
  | higher (sketch : Sketch)

structure Cell where
  owner : Job
  code : Code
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
  let r := j.request
  if r.sort.level ≠ rank ∨ k ≤ rank then none else
  match r.sort with
  | .nat =>
    let (x,y) ← r.d.ends
    let expected ← goal .nat r.mode x y
    if !(atPort r.roof r.negativePort (neg expected)) then none else
    let Q ← push rank (Cell.mk j .nat []) A.sealed
    return {A with sealed := Q}
  | .set _ =>
    let s ← prepare k r
    let rs ← collect rank r.roof s
    let (B,slots) ← allocAll A rs
    let Q ← push rank (Cell.mk j (.higher s) slots) B.sealed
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
    if decide (C = r.roof ∧ r.sort.level < parentRank) &&
        sameRequest j.request r && sameRequest d.job.request r then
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
  let p : Tree ← match c.code with
    | .nat => do
      if rank ≠ 0 ∨ ¬ c.children.isEmpty then none else
      let .ready t ← prepare k r | none
      pure t
    | .higher s => do
      if rank = 0 then none else
      let (t,[]) ← fillPinned old rank r.roof s c.children | none
      pure t
  if p.audit k r.roof then some (⟨c.owner,p⟩::old) else none

def rising (k : Nat) (bs : List (List Cell)) (rank : Nat)
    (D : List Done) : Option (List Done) :=
  match bs with
  | [] => some D
  | h::t => do
    let old ← h.foldlM (solveOne k rank) D
    rising k t (rank+1) old

def dispatch (k ranks : Nat) (roots : List Request) : Option (List Done × List Job) := do
  if k < ranks then none else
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



structure Exterior where
  roof : Br
  rankBound : Nat
  sketch : Sketch

def fillExteriors (k : Nat) (D : List Done) (ids : List Job) :
    List (Exterior × Nat) → Option (List Tree)
  | [] => if ids.isEmpty then some [] else none
  | (x,n)::xs => do
    let assigned := ids.take n
    if assigned.length ≠ n then none else
    let (p,[]) ← fillPinned D x.rankBound x.roof x.sketch assigned | none
    if !(p.audit k x.roof) then none else
    let t ← fillExteriors k D (ids.drop n) xs
    return p::t

/-- Prepare every exterior and all descendant headers before the first
literal arithmetic/Number solution. Original exterior order retained. -/
def solveBatch (k : Nat) (xs : List Exterior) : Option (List Tree) := do
  let reqs ← xs.mapM (fun r =>
    if r.rankBound ≤ k then collect r.rankBound r.roof r.sketch else none)
  let (D,ids) ← dispatch k k reqs.flatten
  fillExteriors k D ids (xs.zip (reqs.map List.length))

namespace Smoke
open StockSealedRelationTermSelf.Smoke (q C body x)

#guard (solveOneRoot 2 q).isSome
#guard !(solveOneRoot 2 {q with d := .natSelf (.succ x) 1}).isSome
#guard !(solveOneRoot 2 {q with d := .natTermSelf {body with basis := []}}).isSome

-- Exact request comparison includes captures/lines, not just endpoint tags.
def shiftedBody : NatTerm := {body with basis := [⟨x,0,.refl x⟩]}
#guard !(sameRequest q {q with d := .natTermSelf shiftedBody})
#guard !(collect 0 C (.hole q)).isSome

end Smoke
end StockTermRelationBuckets
