import SourceProofTransport.Source.StockIndInitialGood
import SourceProofTransport.Source.StockIndStationaryGeneral

/-! The exact two source-generated arms are not input assumptions:
their occurrence roofs and moved Nat fields are per actual pair. -/
namespace StockIndPairInitial
open Z3Source RichGentzen RichGentzen.Signed
open StockTheoryLeafEnvelope (Request nominal Root Sealed)
open StockIndMatrixEnvelope StockIndCovFrameWitness StockIndPrepareRoster
open StockIndPrepareTotal StockIndOuterShell StockIndInitialGood
open StockTesterGoodCore (Above more chain)
open StockTesterGoodGuards (rightFAbove)
open StockPALeavesSymbolicThree (rightF leftT stepBody invMatrix)

theorem throughOuter (r : Request) (P S Z : E) : Above r.target (outerRoof r P S Z) :=
  chain (rightFAbove Z (.arr (Step P S) (Goal P)) r.target)
    (rightFAbove (Step P S) (Goal P) (rightF Z (.arr (Step P S) (Goal P)) r.target))

theorem throughInv (r : Request) (P S Z : E) : Above r.target (invRoof r P S Z) := by
  let F := outerRoof r P S Z
  let a := E.p 0 (bound F)
  let n := E.number a
  let p := instBody P a
  let H := rightF n p (neg (.arr n p)::F)
  let G := Guard P
  let m := E.ap (W P) a
  let V' := pos (.arr G m)::H
  have f : Above r.target F := throughOuter r P S Z
  have hh : Above F H := chain (more F [neg (.arr n p)]) (rightFAbove n p _)
  have vv : Above H V' := more H [pos (.arr G m)]
  have end' : Above V' (invRoof r P S Z) := more V' [neg G,neg (.conj G (.neg m))]
  exact chain f (chain hh (chain vv end'))

theorem throughPair (r : Request) (φ : Fm) (P S Z : E) (v : Bool) :
    Above r.target (pair r φ P S Z v).roof := by
  let C := park r P S Z
  let W' := W P
  let raw := invMatrix W'
  let a := E.p 0 (bound C)
  let D := neg (.all 0 (E.plug a 1 raw))::C
  let b := E.p 0 (bound D)
  let l := if v then b else a
  let t := if v then a else b
  let f := E.arr (.ap W' a) (.ap W' b)
  let g := E.arr (.ap W' b) (.ap W' a)
  let z := E.eq a b
  let M := E.conj f g
  let B := pairCtx P a b v D
  let C' := rightF (.ap W' l) (.ap W' t) B
  have cap : Above r.target C := chain (throughInv r P S Z) (more _ [neg (.invariant W')])
  have pre : Above C D := more C [neg (.all 0 (E.plug a 1 raw))]
  have B0 : Above D (rightF z M (neg (.arr z M)::D)) :=
    chain (more D [neg (.arr z M)]) (rightFAbove z M _)
  have B1 : Above (rightF z M (neg (.arr z M)::D)) B := more _ [neg (if v then g else f)]
  have C0 : Above B C' := rightFAbove _ _ _
  have C1 : Above C' (pair r φ P S Z v).roof :=
    more _ [neg (instBody P t),neg (.conj (.number t) (instBody P t)),
      pos (.number l),pos (instBody P l),pos (.conj (.number l) (instBody P l))]
  exact chain cap (chain pre (chain B0 (chain B1 (chain C0 C1))))

theorem pairReady {R : Root} {path : Site} (s : Sealed R path) (φ : Fm)
    (rule : s.request.rule = .ind φ) (hk : 1 < s.request.context.length) (v : Bool) :
    let r := s.request
    let ν := nominal r.scope
    let P := form (enter ν .nat) φ
    let S := form (enter ν .nat) φ.substSucc
    let Z := form ν (φ.subst .nat 0 (.num .zero))
    Initial (pair r φ P S Z v) := by
  let r := s.request
  let ν := nominal r.scope
  let P := form (enter ν .nat) φ
  let S := form (enter ν .nat) φ.substSucc
  let Z := form ν (φ.subst .nat 0 (.num .zero))
  let q := pair r φ P S Z v
  have guard := StockIndOriginalGuardTable.source s φ rule
  have valid : q.valid r.context.length = true := trueDirectionalHeader _ _ _ _ _ _ _ _
  have hn : 0 < r.context.length := by have k := hk; change 1 < r.context.length at k; omega
  have l : OK r.context.length [] q.left (.obj 0) := by cases v <;> exact .p hn
  have t : OK r.context.length [] q.point (.obj 0) := by cases v <;> exact .p hn
  exact ⟨hk,rule,rfl,valid,throughPair r φ P S Z v,l,t,guard⟩

end StockIndPairInitial
