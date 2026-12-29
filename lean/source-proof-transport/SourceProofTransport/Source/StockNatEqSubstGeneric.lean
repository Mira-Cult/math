import SourceProofTransport.Source.StockNatMatrixCov
import GuardedSequentEditor.Occurrence.LogicalBase

/-! Private unrun generic Nat EqSubst theory kit. Opens the original
positive guarded equation before preparing arbitrary matrix covariance. -/
namespace StockNatEqSubstGeneric
open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal
open StockTheoryLeafEnvelope
open StockNatMatrixCov (Frame Basis GuardCell selfBasis selfCell atPort)

def frame (r : Request) (a b : E) (C : Br) (prefixSize : Nat) : Option Frame := do
  let ν := nominal r.scope
  if C.drop prefixSize ≠ r.target ∨
      ¬ atPort C 0 (pos (.number b)) ∨ ¬ atPort C 1 (pos (.eq a b)) ∨
      ¬ atPort C 2 (pos (.number a)) then none else
  let gs := r.ports.filterMap (fun p =>
    match p.coordinate with
    | .guard s i => some (GuardCell.mk s i (ν s i) (r.target.length-p.index))
    | _ => none)
  let old ← (List.range (r.context.depth .nat)).mapM (fun i => do
    let g ← gs.find? (fun g => decide (g.sort = .nat ∧ g.index = i))
    return selfCell g.tag g.fromTail)
  let nextGuards := gs.map (fun g =>
    if g.sort = SortTy.nat then {g with index := g.index+1} else g)
  let src := StockNominalShells.push ν .nat a
  let dst := StockNominalShells.push ν .nat b
  let d := Line.hyp a b
  let x := selfBasis a (C.length-2)
  let y := selfBasis b C.length
  let rows := StockNatMatrixCov.Cell.mk x y d :: old
  return ⟨src,dst,rows,nextGuards⟩

def make {R : Root} {path : Site} (s : Sealed R path) : Option Reply := do
  let r := s.request
  let .eqSubst .nat (.num a) (.num b) phi := r.rule | none
  let k := r.context.length
  let ν := nominal r.scope
  let x := num ν a
  let y := num ν b
  let C := r.target
  let i := r.ports.length-3
  let some source := r.ports[i]? | none
  let some subject := r.ports[i+1]? | none
  let some dest := r.ports[i+2]? | none
  if source.source ≠ .equalityInput ∨ subject.source ≠ .subjectInput ∨
      dest.source ≠ .result ∨ source.index ≠ i ∨ subject.index ≠ i+1 ∨
      dest.index ≠ i+2 ∨ ¬ atPort C i (pos (E.equality .nat x y)) then none else
  let nx := E.number x
  let ny := E.number y
  let e := E.eq x y
  let D := [pos ny,pos e,pos nx,pos (.conj ny e)] ++ C
  let H ← frame r x y D 4
  let p ← StockNatMatrixCov.prepare H phi D (i+5) (i+6)
  let q ← StockNatMatrixCov.solve k D p
  let literal := Tree.andT nx (.conj ny e) (.andT ny e q)
  let out : Reply := ⟨r,StockLogicalBase.embed literal⟩
  if literal.audit k C && accept s out then some out else none

def kit : Kit := fun r => do
  let s ← «seal» r.root r.sourcePath
  if s.request = r then make s else none

namespace Candidate

def R : Root := ⟨[1,0,1],
  .eqSubst .nat (.num (.add (.var 0) .zero)) (.num (.succ (.var 0)))
    StockIndMatrixEnvelope.Smoke.nestedPhi⟩

def valid : Bool := Id.run do
  let some s := «seal» R [] | return false
  let some answer := construct s kit | return false
  return accept s answer

def oppositeRole : Bool := Id.run do
  let some s := «seal» R [] | return false
  let i := s.request.ports.length-3
  let some p := s.request.ports[i]? | return false
  let forged := s.request.ports.take i ++ [{p with source := .subjectInput}] ++
    s.request.ports.drop (i+1)
  return (kit {s.request with ports := forged}).isNone

end Candidate
end StockNatEqSubstGeneric
