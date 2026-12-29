import SourceProofTransport.Source.StockTheoryLeafInitial
import SourceProofTransport.Source.StockIndMemberSymbolic

/-! Unrun exact additional material dispatch. There is deliberately no
fallback from same printed formulas, scope sizes, or reversed operands. -/
namespace StockTheoryScopedKits
open Z3Source RichGentzen RichGentzen.Internal
open StockTheoryLeafEnvelope

def indExact (r : Request) : Bool :=
  decide (r.context = StockIndMemberSymbolic.Smoke.c ∧ r.scope = [] ∧
    r.rule = .ind StockIndMemberSymbolic.Smoke.phi ∧
    r.originalSequent = StockIndMemberSymbolic.Smoke.q)

def realMoveExact (r : Request) : Bool :=
  decide (r.context = StockEqSubstRealClass.Smoke.c ∧ r.scope = [] ∧
    r.rule = .eqSubst .real StockEqSubstRealClass.Smoke.a
      StockEqSubstRealClass.Smoke.b StockEqSubstRealClass.Smoke.phi ∧
    r.originalSequent = StockEqSubstRealClass.Smoke.q)

def realReflExact (r : Request) : Bool :=
  decide (r.context = StockEqSubstRealClass.Smoke.c ∧ r.scope = [] ∧
    r.rule = .eqRefl .real StockEqSubstRealClass.Smoke.a ∧
    r.originalSequent = StockEqSubstRealClass.Smoke.reflQ)

def known : Kit := fun r =>
  if indExact r then
    some ⟨r,StockLogicalBase.embed (StockIndMemberSymbolic.kit (names .real 0) r.target)⟩
  else if realMoveExact r then
    some ⟨r,StockLogicalBase.embed (StockEqSubstRealClass.frozen names r.target)⟩
  else if realReflExact r then
    some ⟨r,StockLogicalBase.embed
      (StockEqSubstRealClass.eqReflHigher .nat (names .real 0) r.target)⟩
  else StockTheoryLeafInitial.initial r

/-- Caller kits remain explicit. A known request is never silently retried
using another provider after returning the wrong bytes or a bad proof. -/
def withExplicit (fallback : Kit) : Kit := fun r =>
  match known r with
  | some a => some a
  | none => fallback r

end StockTheoryScopedKits
