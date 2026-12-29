import SourceProofTransport.Source.StockTheoryRelationAdapters
import SourceProofTransport.Source.StockNatMatrixCov

/-! Unrun actual known syntax-kit policy. No legacy fixed R(n) Ind
fallback, no material normalization, no dynamic evidence fabricated. -/
namespace StockTheoryNatCovKits
open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal
open StockTheoryLeafEnvelope
open StockLogicalInput23 (NatKit GuardRequest variableKey)

/-- A bare Request is not a Sealed value. Re-seek its original Pf,
re-derive its exact typed aperture, and compare before asking for material. -/
def knownInd (r : Request) : Option Reply := do
  let .ind _ := r.rule | none
  let s ← «seal» r.root r.sourcePath
  if s.request ≠ r then none else
    let p ← StockNatMatrixCov.serveInd s
    return ⟨s.request,StockLogicalBase.embed p⟩

def selfLayout (ν : Names) (c : Ctx) (prefixLen : Nat) : StockScopedLinkedNumber.Layout :=
  (List.range (c.depth .nat)).map fun i =>
    let x := ν .nat i
    ⟨x,prefixLen+i,.refl x⟩

/-- The ordinary compound source witness has a self-linked layout: each
authored Nat variable uses its own exact old Number row. Genuine nonself
links are introduced only INSIDE covariance at the actual exposed Eq
line; a raw GuardRequest is not authority to choose such a link. -/
def knownNumbers : NatKit := fun r => do
  if (variableKey r.witness).isSome then none else
  let .num t := r.witness | none
  let ν := nominal (r.current.map (fun b => ⟨b.issuer,b.sort,b.label⟩))
  let v := RichGentzen.num ν t
  if !(decide (r.sort = .nat ∧ 1 < r.context.length ∧ r.object = v ∧
        r.negative = .number v ∧ r.goal[0]? = some (neg r.negative)) &&
      t.wf r.context) then none else
  let L := selfLayout ν r.context r.prefixLen
  let p ← StockScopedLinkedNumber.prepareNumber r.context.length ν L t r.goal
  return StockLogicalBase.embed p

/-- The same sealed NatPair solver gives the ordinary literal Nat EqRefl
branch with two linked Number challenges. Both links are true self bases. -/
def knownNatRefl (r : Request) (t : NumTm) : Option Reply := do
  if r.rule ≠ .eqRefl .nat (.num t) ∨ ¬ (1 < r.context.length) then none else
  let ν := nominal r.scope
  let vs := (List.range (r.context.depth .nat)).map (ν .nat)
  let p : StockNatMatrixCov.NumPlan := ⟨t,vs,selfLayout ν r.context 0⟩
  let x := RichGentzen.num ν t
  let _ ← StockTheoryRelationAdapters.physical r (.right 0) (neg (.equality .nat x x))
  let out ← StockNatMatrixCov.NatPair.solve r.context.length ⟨r.target,p,p,.refl x⟩
  return ⟨r,StockLogicalBase.embed out⟩

/-- Select generic Nat-matrix Ind exclusively. Other original theory
forms retain the earlier exact policies. The unused lower Cov service here
cannot be reached: the outer Ind case already selected knownInd. -/
def knownTheory : Kit := fun r =>
  match r.rule with
  | .ind _ => knownInd r
  | .eqRefl .nat (.num t) => knownNatRefl r t
  | _ => StockTheoryRelationAdapters.theory (fun _ => none) r

end StockTheoryNatCovKits
