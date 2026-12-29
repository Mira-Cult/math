import SourceProofTransport.Source.StockTheoryScopedKits
import SourceProofTransport.Source.StockRelationBuckets
import SourceProofTransport.Source.StockIndMatrixEnvelope

/-! Unrun optional source-to-material adapters. The original leaf and
Number request types remain the exact owned interfaces; subordinate
relation/Cov requests are not replacement source tickets. -/
namespace StockTheoryRelationAdapters
open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal
open StockLogicalInput23 (GuardRequest NatKit)
open StockTheoryLeafEnvelope (Kit Request SourcePos Port nominal)

/-- The Nat guard block is first in the canonical inherited bracket.
The declared guard sibling has an independently checked new prefix. -/
def natPorts (c : Ctx) (prefixLen : Nat) : List Nat :=
  (List.range (c.depth .nat)).map (prefixLen + ·)

def number : NatKit := fun r => do
  let .num t := r.witness | none
  let ν := nominal (r.current.map (fun x => ⟨x.issuer,x.sort,x.label⟩))
  let x := RichGentzen.num ν t
  if decide (1 < r.context.length ∧ r.sort = .nat ∧ r.object = x ∧
      r.negative = .number x ∧ r.goal[0]? = some (neg r.negative)) &&
      t.wf r.context &&
      StockScopedNumber.hasOrderedSupports ν t r.goal (natPorts r.context r.prefixLen) then
    some (StockLogicalBase.embed (StockScopedNumber.number ν t r.goal))
  else none

/-- Choose a labeled original source coordinate, and check its actual
signed target row. Do not search by the formula. -/
def physical (r : Request) (p : SourcePos) (expected : Signed) : Option Nat := do
  let q ← r.ports.find? (fun x => decide (x.coordinate = p))
  if q.row = expected ∧ r.target[q.index]? = some expected then some q.index else none

def reflexive (r : Request) (s : SortTy) (u : Tm) : Option Tree := do
  let ν := nominal r.scope
  let x := obj ν u
  let dest ← physical r (.right 0) (neg (.equality s x x))
  match s,u with
  | .nat,.num t =>
    if StockScopedNumber.hasOrderedSupports ν t r.target (natPorts r.context 0) then
      some (StockScopedNumber.eqRefl ν t r.target)
    else none
  | .set elem,.setVar t i =>
    if t = elem then
      let p ← physical r (.guard s i) (pos (.guard s x))
      StockRelationBuckets.solveOneRoot r.context.length
        ⟨s,.relation,.read x x p,r.target,dest⟩
    else none
  | _,_ => none

/-- Current Nat member-matrix island. The actual +Rel0 source row exposes
Num(left), Num(right), and the oriented raw Eq. Offset 4 is the exact
two-AndT corridor in ScopedNumber.eqSubstMember. -/
def natMemberMove (r : Request) (a b t : NumTm) (observer : Nat) : Option Tree := do
  let ν := nominal r.scope
  let A := RichGentzen.num ν a
  let B := RichGentzen.num ν b
  let Q := ν .real observer
  let u := StockScopedNumber.openNat ν A
  let v := StockScopedNumber.openNat ν B
  let x := RichGentzen.num u t
  let y := RichGentzen.num v t
  let _ ← physical r (.left 0) (pos (.equality .nat A B))
  let _ ← physical r (.left 1) (pos (.ap Q x))
  let _ ← physical r (.right 0) (neg (.ap Q y))
  let _ ← physical r (.guard .real observer) (pos (.guard .real Q))
  let rawEq := E.eq A B
  let roof := [pos (.number B),pos rawEq,pos (.number A),pos (.conj (.number B) rawEq)] ++ r.target
  let old := natPorts r.context 4
  if StockScopedNumber.hasOrderedSupports u t roof (2 :: old) &&
      StockScopedNumber.hasOrderedSupports v t roof (0 :: old) then
    some (StockScopedNumber.eqSubstMember ν a b t observer r.target)
  else none

abbrev CovKit := StockIndMatrixEnvelope.Cov → Option Tree

/-- The two matrix covariance duties are explicitly supplied. The approved
Ind skeleton, including exact saved direction/roof, is not inferred from
any incoming covariance proof. -/
def ind (cov : CovKit) (r : Request) : Option Tree := do
  let plan ← StockIndMatrixEnvelope.sealPlan r
  let [f,b] := plan.plan.holes | none
  let fp ← cov f.work
  let bp ← cov b.work
  StockIndMatrixEnvelope.finish r plan fp bp

/-- Known exact R(n) covariance instantiation; not arbitrary Phi. -/
def memberCov : CovKit := fun x =>
  if StockTheoryScopedKits.indExact x.owner &&
      decide (x.matrix = StockIndMemberSymbolic.Smoke.phi) then
    some (StockIndMemberSymbolic.moveMember (names .real 0)
      x.left x.point x.line x.roof)
  else none

def reply (r : Request) (p : Tree) : StockTheoryLeafEnvelope.Reply :=
  ⟨r,StockLogicalBase.embed p⟩

/-- Optional adapters for exact currently handled families. PA6 and closed
Comp still come from the initial kits. General Comp, higher arbitrary
EqSubst matrices, and missing Cov duties return none. These functions
propose literal data; construct/auditHook must still verify exact installed
proof and original request independently. -/
def theory (cov : CovKit) : Kit := fun r =>
  match r.rule with
  | .ext s => (StockRelationBuckets.extBucket r.context.length s r.target).map (reply r)
  | .eqRefl s u => (reflexive r s u).map (reply r)
  | .eqSubst .nat (.num a) (.num b) (.mem .nat (.num t) (.setVar .nat i)) =>
    (natMemberMove r a b t i).map (reply r)
  | .eqSubst _ _ _ _ =>
    if StockTheoryScopedKits.realMoveExact r then
      (StockRelationBuckets.frozenMove r.target).map (reply r)
    else none
  | .ind _ => (ind cov r).map (reply r)
  | .pa _ | .comp _ _ => StockTheoryLeafInitial.initial r

end StockTheoryRelationAdapters
