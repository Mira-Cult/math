import Lean
import GuardedSequentEditor.Occurrence.Envelope
import SourceProofTransport.Source.StockCanonicalSpec
import SourceProofTransport.Source.StockNatMatrixCov
import SourceProofTransport.Source.StockSetMatrixCov
import SourceProofTransport.Source.StockTermRelationBuckets

/-! Optional, unrun. Direct data-only proof mint from an actual original Comp
seal. No Stock.run/normalize, Clip, Native claim, observer, or spend.

Dependencies: exact private StockTheoryLeafEnvelope, StockNatMatrixCov,
StockSetMatrixCov, StockTermRelationBuckets, and pinned #870 StockCanonicalSpec.
The two matrix solvers are staged separately; so is this file. -/
namespace StockCompCanonicalDirect
open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal
open StockPALeavesSymbolicThree (rightF)

inductive Need where
  | good (request : StockSealedRelationTermSelf.Request)
  | nat (roof : Br) (plan : StockNatMatrixCov.Plan)
  | set (roof : Br) (plan : StockSetMatrixCov.Plan)

def Need.roof : Need → Br
  | .good r => r.roof
  | .nat C _ | .set C _ => C

/-- Exact prebooked exteriors for the common rank buckets.
NatCov has its own already prepared fixed NatPair leaf plan. -/
def Need.exterior (k : Nat) : Need → Option StockTermRelationBuckets.Exterior
  | .good r => some ⟨r.roof,k,.hole r⟩
  | .nat _ _ => none
  | .set C p => some ⟨C,k,p⟩

inductive Code where
  | literal (p : Tree)
  | request (work : Need)
  | notT (a : E) (p : Code)
  | notF (a : E) (p : Code)
  | andT (a b : E) (p : Code)
  | andF (a b : E) (left right : Code)
  | allT (s : Nat) (a t : E) (p : Code)
  | fresh (s : Nat) (a : E) (n : Nat) (p : Code)
  | betaT (s : Nat) (a t : E) (p : Code)
  | betaF (s : Nat) (a t : E) (p : Code)

def negImp (a b : E) (p : Code) : Code :=
  .notF (.conj a (.neg b)) (.andT a (.neg b) (.notT b p))

structure Job where
  route : Site
  work : Need

/-- The literal preorder of need occurrences. For each sibling the roof is
calculated from the parent's syntax and which sign it opens, never from an
answer to the other sibling. -/
def schedule (C : Br) (route : Site) (code : Code) : Option (List Job) :=
  match code with
  | .literal _ => some []
  | .request r => if C = r.roof then some [⟨route,r⟩] else none
  | .notT a p => schedule (neg a::C) (route++[0]) p
  | .notF a p => schedule (pos a::C) (route++[0]) p
  | .andT a b p => schedule (pos a::pos b::C) (route++[0]) p
  | .andF a b p q => do
    let l ← schedule (neg a::C) (route++[0]) p
    let r ← schedule (neg b::C) (route++[1]) q
    return l++r
  | .allT _ a t p | .betaT _ a t p =>
    schedule (pos (E.plug t 0 a)::C) (route++[0]) p
  | .fresh s a n p => schedule (neg (E.plug (.p s n) 0 a)::C) (route++[0]) p
  | .betaF _ a t p => schedule (neg (E.plug t 0 a)::C) (route++[0]) p
termination_by structural code

private structure Answer where
  route : Site
  roof : Br
  tree : Tree

/-- Interleave already checked relation-exterior answers with the fixed
NatCov plans, preserving the original exterior order. -/
private def resolveAll (k : Nat) : List Job → List Tree → Option (List Answer)
  | [],ts => if ts.isEmpty then some [] else none
  | j::tail,ts => do
    let (p,others) ← match j.work with
      | .nat C p => (StockNatMatrixCov.solve k C p).map (fun t => (t,ts))
      | .good _ | .set _ _ => match ts with
        | [] => none
        | h::rest => some (h,rest)
    if !(p.audit k j.work.roof) then none else
    let out ← resolveAll k tail others
    return ⟨j.route,j.work.roof,p⟩::out

private def fill (C : Br) (route : Site) (code : Code)
    (answers : List Answer) : Option (Tree × List Answer) :=
  match code with
  | .literal p => some (p,answers)
  | .request r => do
    let a::rest := answers | none
    if route = a.route ∧ C = r.roof ∧ C = a.roof then some (a.tree,rest) else none
  | .notT a p => do
    let (q,rest) ← fill (neg a::C) (route++[0]) p answers
    return (.notT a q,rest)
  | .notF a p => do
    let (q,rest) ← fill (pos a::C) (route++[0]) p answers
    return (.notF a q,rest)
  | .andT a b p => do
    let (q,rest) ← fill (pos a::pos b::C) (route++[0]) p answers
    return (.andT a b q,rest)
  | .andF a b p q => do
    let (l,rs) ← fill (neg a::C) (route++[0]) p answers
    let (r,rest) ← fill (neg b::C) (route++[1]) q rs
    return (.andF a b l r,rest)
  | .allT s a t p => do
    let (q,rest) ← fill (pos (E.plug t 0 a)::C) (route++[0]) p answers
    return (.allT s a t q,rest)
  | .fresh s a n p => do
    let (q,rest) ← fill (neg (E.plug (.p s n) 0 a)::C) (route++[0]) p answers
    return (.fresh s a n q,rest)
  | .betaT s a t p => do
    let (q,rest) ← fill (pos (E.plug t 0 a)::C) (route++[0]) p answers
    return (.betaT s a t q,rest)
  | .betaF s a t p => do
    let (q,rest) ← fill (neg (E.plug t 0 a)::C) (route++[0]) p answers
    return (.betaF s a t q,rest)
termination_by structural code

structure Blueprint where
  source : StockTheoryLeafEnvelope.Request
  witness : E
  body : E
  good : E
  spec : E
  code : Code

def Blueprint.roster (p : Blueprint) : Option (List Job) :=
  schedule p.source.target [] p.code

def render (p : Blueprint) : Option Tree := do
  let k := p.source.context.length
  let jobs ← p.roster
  let solved ← StockTermRelationBuckets.solveBatch k (jobs.filterMap (fun j => j.work.exterior k))
  let answers ← resolveAll k jobs solved
  let (out,[]) ← fill p.source.target [] p.code answers | none
  if out.audit k p.source.target then some out else none

/-- A kept old source coordinate comes from its sealed port, not from a match
on its displayed formula in a later frame. New displayed rows are prefixes. -/
private def oldNat (q : StockTheoryLeafEnvelope.Request) (C : Br) : Option (List StockNatMatrixCov.GuardCell) := do
  if C.length < q.target.length ∨ C.drop (C.length-q.target.length) ≠ q.target
  then none else
  let v := StockTheoryLeafEnvelope.nominal q.scope
  let gs := q.ports.filterMap (fun p =>
    match p.coordinate with
    | .guard s i =>
      some (StockNatMatrixCov.GuardCell.mk s (if s = .nat then i+1 else i) (v s i)
        (q.target.length-p.index))
    | _ => none)
  if gs.all (fun g => decide (0 < g.fromTail ∧ g.fromTail ≤ C.length) &&
    StockSealedRelationTermSelf.atPort C (C.length-g.fromTail) (pos (E.guard g.sort g.tag)))
  then some gs else none

/-- One original Nat distinguished coordinate. The pair is really opened
into Number(x), Number(y), and Eq(x,y); basis definitions point at each
actual port, and covariance reversal reverses only the oriented pair. -/
private def natDirection (q : StockTheoryLeafEnvelope.Request) (χ : Fm) (x y : E)
    (rev : Bool) (C : Br) (cross input output : Nat) : Option Code := do
  if !(StockSealedRelationTermSelf.atPort C cross (pos (E.equality .nat x y))) then none else
  let old ← oldNat q C
  let v := StockTheoryLeafEnvelope.nominal q.scope
  let left := E.number x
  let right := E.number y
  let eq := E.eq x y
  let pair := E.conj right eq
  let D := [pos right,pos eq,pos left,pos pair] ++ C
  let b := D.length
  let oldNums ← (List.range (q.context.depth .nat)).mapM (fun i => do
    let g ← old.find? (fun c => decide (c.sort = .nat ∧ c.index = i+1))
    return StockNatMatrixCov.selfCell g.tag g.fromTail)
  let new : StockNatMatrixCov.Cell := ⟨StockNatMatrixCov.selfBasis x (b-2),StockNatMatrixCov.selfBasis y b,.hyp x y⟩
  let H : StockNatMatrixCov.Frame :=
    ⟨StockNominalShells.push v .nat x,StockNominalShells.push v .nat y,new::oldNums,old⟩
  let p ← StockNatMatrixCov.prepare (if rev then H.rev else H) χ D (input+4) (output+4)
  return .andT left pair (.andT right eq (.request (.nat D p)))

private def covDirection (q : StockTheoryLeafEnvelope.Request) (s : SortTy) (χ : Fm) (x y : E)
    (rev : Bool) (C : Br) (cross input output : Nat) : Option Code :=
  match s with
  | .nat => natDirection q χ x y rev C cross input output
  | .set _ => do
    let H ← StockSetMatrixCov.start q s x y C cross
    let p ← StockSetMatrixCov.prepare (if rev then H.rev else H) χ C input output
    return .request (.set C p)

/-- Under a signed membership implication, open the actual canonical beta
redexes and divide destination Good from destination matrix. Two children
receive independent static requests, with the real lower +cross at slot 11. -/
private def direction (q : StockTheoryLeafEnvelope.Request) (s : SortTy) (χ : Fm) (a : E)
    (x y : E) (rev : Bool) (C : Br) : Option Code := do
  let g := E.guard s (.slot 0)
  let body := E.conj g a
  let u := if rev then y else x
  let v := if rev then x else y
  let gu := E.guard s u
  let gv := E.guard s v
  let au := E.plug u 0 a
  let av := E.plug v 0 a
  let D := [neg (.conj gv av),pos gu,pos au,pos (.conj gu au)] ++ C
  let Lo := neg gv::D
  let Hi := neg av::D
  let cross := E.equality s x y
  if !(StockSealedRelationTermSelf.atPort C 6 (pos cross) && StockSealedRelationTermSelf.atPort Lo 11 (pos cross) &&
      StockSealedRelationTermSelf.atPort Hi 3 (pos au) && StockSealedRelationTermSelf.atPort Hi 0 (neg av)) then none else
  let d : StockSealedRelationTermSelf.Desc := .read x y 11
  let self := if rev then StockSealedRelationTermSelf.Desc.trans d (.sym d) else .trans (.sym d) d
  let lower : Code := .request (.good ⟨s,.good,self,Lo,0⟩)
  let upper ← covDirection q s χ x y rev Hi 11 3 0
  return .betaT s.level body u (.andT gu au
    (.betaF s.level body v (.andF gv av lower upper)))

private def goodCode (q : StockTheoryLeafEnvelope.Request) (s : SortTy) (χ : Fm) (a w : E)
    (C : Br) : Option Code := do
  let m := StockSealedRelationTermSelf.relBody s w w
  let j := s.level
  let n := bound C
  let x := E.p j n
  let m' := E.plug x 1 m
  let D := neg (.all j m')::C
  let n' := bound D
  let y := E.p j n'
  let l := E.ap w x
  let r := E.ap w y
  let z := E.equality s x y
  let f := E.arr l r
  let g := E.arr r l
  let I := E.conj f g
  let F := rightF z I (neg (E.arr z I)::D)
  let A := rightF l r (neg f::F)
  let B := rightF r l (neg g::F)
  let p ← direction q s χ a x y false A
  let q' ← direction q s χ a x y true B
  return .fresh j (.all j m) n (.fresh j m' n' (negImp z I
    (.andF f g (negImp l r p) (negImp r l q'))))

/-- Only the actual sealed, uniquely addressed original right Comp result.
The raw and target binder calculations are independently compared here. -/
def prepareRequest (q : StockTheoryLeafEnvelope.Request) : Option Blueprint := do
  if StockTheoryLeafEnvelope.reserve q.root q.sourcePath ≠ some q then none else
  let .comp s χ := q.rule | none
  let p ← q.ports.getLast?
  let k := q.context.length
  if !(decide (1 < k ∧ s.level+1 < k) && well k q.target) then none else
  let v := StockTheoryLeafEnvelope.nominal q.scope
  let a := form (enter v s) χ
  let a' := form (enter (enter v (.set s)) s) (χ.lift (.set s) 0)
  let g := E.guard s (.slot 0)
  let w := StockCanonicalSpec.witness s.level g a
  let G := E.guard (.set s) w
  let spec := StockCanonicalSpec.canonicalSpec s.level g a
  let shell := E.conj (E.guard (.set s) (.slot 0))
    (.all s.level (.arr g (.iff (.ap (.slot 1) (.slot 0)) a')))
  let θ := E.ex (s.level+1) shell
  if p.source ≠ .result ∨ p.coordinate ≠ .right 0 ∨ p.row ≠ neg θ ∨
    StockSealedRelationTermSelf.atPort q.target p.index (neg θ) = false ∨ E.plug w 0 shell ≠ .conj G spec then none else
  let U := E.all (s.level+1) (.neg shell)
  let W := E.plug w 0 shell
  let D := neg W :: pos (E.plug w 0 (.neg shell)) :: pos U :: q.target
  let gd ← goodCode q s χ a w (neg G::D)
  let cert := StockCanonicalSpec.buildCanonicalSpec s.level g a D
  let code := Code.notF U (.allT (s.level+1) (.neg shell) w
    (.notT W (.andF G spec gd (.literal cert))))
  return ⟨q,w,a,G,spec,code⟩

def prepare {R : StockTheoryLeafEnvelope.Root} {path : Site} (q : StockTheoryLeafEnvelope.Sealed R path) : Option Blueprint :=
  prepareRequest q.request

def serve {R : StockTheoryLeafEnvelope.Root} {path : Site} (q : StockTheoryLeafEnvelope.Sealed R path) : Option Tree :=
  (prepare q).bind render

def kit : StockTheoryLeafEnvelope.Kit := fun q => do
  let p ← prepareRequest q
  let t ← render p
  return ⟨q,StockLogicalBase.embed t⟩

namespace Smoke

/-- One authored binder and one occurrence using its bound higher
predicate at the distinguished subject: impredicative at every s. -/
def mixed (s : SortTy) : Fm :=
  .all (.set s) (.mem s (Tm.var0 s) (Tm.var0 (.set s)))

def mixedRoot (s : SortTy) : StockTheoryLeafEnvelope.Root :=
  ⟨Ctx.empty (s.level+2),.comp s (mixed s)⟩

def goodPath (dir : Nat) : Site :=
  List.replicate 9 0 ++ [dir] ++ List.replicate 6 0 ++ [0]

def covPath (s : SortTy) (dir : Nat) : Site :=
  List.replicate 9 0 ++ [dir] ++ List.replicate 6 0 ++ [1] ++
    (if s = .nat then [0,0] else [])

def run (r : StockTheoryLeafEnvelope.Root) : Bool := Id.run do
  let some q := StockTheoryLeafEnvelope.seal r [] | return false
  let some p := prepare q | return false
  let some jobs := p.roster | return false
  -- Two Good leaves plus two independent covariance leaves.
  let .comp s _ := q.request.rule | return false
  if jobs.map Job.route != [goodPath 0,covPath s 0,goodPath 1,covPath s 1]
  then return false
  let some t := render p | return false
  return t.audit r.context.length q.request.target

def goodOpen : StockTheoryLeafEnvelope.Root := ⟨[0,0,1],.comp .real (mixed .real)⟩
def shadowOpen : StockTheoryLeafEnvelope.Root :=
  ⟨[0,0,1],.comp .real (.all .cls (.mem .real (Tm.var0 .real) (Tm.var .cls 1)))⟩

def orderedShadow : Bool := Id.run do
  let some a := StockTheoryLeafEnvelope.seal goodOpen [] | return false
  let some b := StockTheoryLeafEnvelope.seal shadowOpen [] | return false
  return a.request.target != b.request.target &&
    (prepareRequest {a.request with target := b.request.target}).isNone &&
    (prepareRequest {a.request with rule := b.request.rule}).isNone

set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

#guard run (mixedRoot .nat)
#guard run (mixedRoot .real)
#guard run goodOpen
#guard run shadowOpen
#guard orderedShadow
#guard !(run ⟨[0,0],.comp .real (mixed .real)⟩)

end Smoke
/-! Stable syntax quotation boundary for the checked private implementations.
The semantic declarations remain private; consumers request only an exact
owner-local resolved name, and unsupported selectors are rejected. -/
open Lean in
def internalName (n : Name) : Option Name :=
  if n == `Answer then some ``Answer else
  if n == `Answer.mk then some ``Answer.mk else
  if n == `fill then some ``fill else
  if n == `resolveAll then some ``resolveAll else
  if n == `oldNat then some ``oldNat else
  if n == `natDirection then some ``natDirection else
  if n == `covDirection then some ``covDirection else
  if n == `direction then some ``direction else
  if n == `goodCode then some ``goodCode else
  none

open Lean in
def internalIdent (n : Name) : MacroM Ident := do
  let some name := internalName n | Macro.throwError s!"Unsupported private selector: {n}"
  pure (mkIdent name)

end StockCompCanonicalDirect
