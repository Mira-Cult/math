import SourceProofTransport.Source.StockSetMatrixCov
import SourceProofTransport.Source.StockTermRelationBuckets
import GuardedSequentEditor.Occurrence.LogicalBase

/-! Private unrun proof-only generic source hooks for Ext and arbitrary
set-sort EqSubst. All lower holes go through one rank-bucket solve. -/
namespace StockBucketTheoryKits
open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal
open StockTheoryLeafEnvelope
open StockSealedRelationTermSelf (Desc Request Sketch impF' atPort diagonal)
open StockPALeavesSymbolicThree (rightF)

def extCore (elem : SortTy) : Fm :=
  .imp
    (.all elem (.iff (.mem elem (Tm.var0 elem) (.setVar elem 1))
                     (.mem elem (Tm.var0 elem) (.setVar elem 0))))
    (.eq (.set elem) (.setVar elem 1) (.setVar elem 0))

def extPlan (ν : Names) (elem : SortTy) (C : Br) : Sketch :=
  let s := SortTy.set elem
  let j := s.level
  let raw := form (enter (enter ν s) s) (extCore elem)
  let rawY := E.arr (E.guard s (.slot 0)) raw
  let rawX := E.arr (E.guard s (.slot 0)) (.all j rawY)
  let xn := bound C
  let x := E.p j xn
  let yy := E.plug x 1 rawY
  let gx := E.guard s x
  let v := E.all j yy
  let D := rightF gx v (neg (E.arr gx v) :: C)
  let yn := bound D
  let y := E.p j yn
  let gy := E.guard s y
  let dg := diagonal elem x y
  let eq := E.equality s x y
  let core := E.arr dg eq
  let F := rightF gy core (neg (E.arr gy core) :: D)
  let both := rightF dg eq F
  let q : StockSealedRelationTermSelf.Request := ⟨s,.relation,.diagonal x y 10 1,both,0⟩
  .fresh j rawX xn
    (impF' gx v (.fresh j yy yn (impF' gy core (impF' dg eq (.hole q)))))

def sealResult {R : Root} {p : Site} (s : Sealed R p) (t : Tree) : Option Reply :=
  let a : Reply := ⟨s.request,StockLogicalBase.embed t⟩
  if accept s a then some a else none

def makeExt {R : Root} {path : Site} (t : Sealed R path) : Option Reply := do
  let r := t.request
  let .ext s := r.rule | none
  let q : Seq := ⟨[],[extFormula s]⟩
  let ν := nominal r.scope
  let C := r.target
  let k := r.context.length
  if r.originalSequent ≠ q ∨ infer r.context (.ext s) ≠ some q ∨
      C ≠ StockNominalShells.bracket ν r.context q then none else
  let proof ← StockTermRelationBuckets.solveRootSketch k k C (extPlan ν s C)
  sealResult t proof

/-- Positions are the original ordered supports selected by reserve
(the guard block length followed by Eq, subject and result). -/
def makeEq {R : Root} {path : Site} (t : Sealed R path) : Option Reply := do
  let r := t.request
  let .eqSubst (.set s) a b phi := r.rule | none
  let u := SortTy.set s
  let ν := nominal r.scope
  let n := r.ports.length-3
  let C := r.target
  let k := r.context.length
  let some e := r.ports[n]? | none
  let some l := r.ports[n+1]? | none
  let some q := r.ports[n+2]? | none
  if e.source ≠ .equalityInput ∨ l.source ≠ .subjectInput ∨ q.source ≠ .result ∨
      e.index ≠ n ∨ l.index ≠ n+1 ∨ q.index ≠ n+2 then none else
  let H ← StockSetMatrixCov.start r u (obj ν a) (obj ν b) C n
  let p ← StockSetMatrixCov.prepare H phi C (n+1) (n+2)
  let proof ← StockTermRelationBuckets.solveRootSketch k k C p
  sealResult t proof

def kit : Kit := fun r => do
  let s ← «seal» r.root r.sourcePath
  if s.request ≠ r then none else
  match r.rule with
  | .ext _ => makeExt s
  | .eqSubst (.set _) _ _ _ => makeEq s
  | _ => none

def extend (old : Kit) : Kit := fun r =>
  match r.rule with
  | .ext _ | .eqSubst (.set _) _ _ _ => kit r
  | _ => old r

namespace Candidate

def admits (R : Root) : Bool := Id.run do
  let some t := «seal» R [] | return false
  let some a := construct t kit | return false
  return accept t a

-- Closed Ext at each of the first three finite element sorts.
def extNat : Bool := admits ⟨Ctx.empty 2,.ext .nat⟩
def extReal : Bool := admits ⟨Ctx.empty 3,.ext .real⟩
def extClass : Bool := admits ⟨Ctx.empty 4,.ext .cls⟩

-- Exact original frozen Class observer and genuine compound Nat argument.
def eqFrozen : Bool := admits StockSetMatrixCov.Smoke.original
def eqCompound : Bool := admits StockSetMatrixCov.Smoke.compound

/-- Two successive quantifiers and both signs, changing a Real argument
of an arbitrary quantified Class observer and a Real membership head.
The Nat old input is protected, and no independent witness proof assumed. -/
def mixed : Root :=
  ⟨[1,2,0],.eqSubst .real (.setVar .nat 0) (.setVar .nat 1)
    (.all .cls (.ex .nat (.imp (.memR 0 0)
      (.and (.memN (.succ (.var 1)) 0) (.memR 0 0)))))⟩

def eqMixed : Bool := admits mixed

def wrongRole : Bool := Id.run do
  let R := StockSetMatrixCov.Smoke.original
  let some s := «seal» R [] | return false
  let n := s.request.ports.length-3
  let some e := s.request.ports[n]? | return false
  let bad := s.request.ports.take n ++ [{e with source := .subjectInput}] ++
    s.request.ports.drop (n+1)
  return (kit {s.request with ports := bad}).isNone

end Candidate
end StockBucketTheoryKits
