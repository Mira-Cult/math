import SourceProofTransport.Lazy.StockLazyUnifiedGuardResume
import SourceProofTransport.Source.StockLegacyNumericQuote
import SourceProofTransport.Source.StockNumberProfilePrepared

set_option warningAsError true

namespace StockLazyUnifiedFront.ScopeCredit
open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (nominal Root)
open StockLogicalInput23 (GuardRequest GuardBasis variableKey provideGuard)
open StockLazyUnifiedGuardPublish (GuardBody)
open StockTheoryNatCovKits (knownNumbers selfLayout)
open StockLegacyNumericQuote (formulaTrees formulaLines trees lines)
open StockNumberProfileCore (cost)
open StockSourceGuardTotal (K)

/-- Independent serialized material prequote for a real pending guard.
It neither runs serveGuard nor prepares/checks any guarded proof. -/
def guardMaterialPreview (r : GuardRequest) : Option Nat :=
  match variableKey r.witness with
  | some _ => some (formulaTrees r.negative + formulaLines r.negative)
  | none =>
    match r.witness with
    | .num t =>
      let nu := nominal (r.current.map (fun b => ⟨b.issuer,b.sort,b.label⟩))
      some (StockNumberProfilePrepared.quote nu (selfLayout nu r.context r.prefixLen) t)
    | _ => none

private theorem numericMaterial {r : GuardRequest} {raw : CutTree}
    (var : variableKey r.witness = none) (actual : knownNumbers r = some raw) :
    ∃ p : Tree, raw = StockLogicalBase.embed p ∧ guardMaterialPreview r = some (cost p) := by
  cases w : r.witness with
  | setVar t i => simp [knownNumbers,w] at actual
  | num t =>
    let nu := nominal (r.current.map (fun b => ⟨b.issuer,b.sort,b.label⟩))
    let L := selfLayout nu r.context r.prefixLen
    let v := RichGentzen.num nu t
    let prep := StockScopedLinkedNumber.prepareNumber r.context.length nu L t r.goal
    have preEq : (if !(decide (r.sort = .nat ∧ 1 < r.context.length ∧ r.object = v ∧
          r.negative = .number v ∧ r.goal[0]? = some (neg r.negative)) && t.wf r.context)
        then none else (do let p ← prep; pure (StockLogicalBase.embed p))) = some raw := by
      unfold knownNumbers at actual
      rw [w] at actual
      have nv : variableKey (.num t) = none := w ▸ var
      simp only [nv,Option.isSome_none,Bool.false_eq_true,↓reduceIte] at actual
      exact actual
    have actual' : (do let p ← prep; pure (StockLogicalBase.embed p)) = some raw := by
      split at preEq
      · contradiction
      · exact preEq
    cases e : prep with
    | none => simp [e,bind,Option.bind] at actual'
    | some p =>
      have value : StockLogicalBase.embed p = raw := by simpa [e,bind,Option.bind] using actual'
      have count := StockNumberProfilePrepared.exactCost e
      refine ⟨p,value.symm,?_⟩
      rw [guardMaterialPreview,var,w,count]

theorem exactGuardMaterial {r : GuardRequest} {fee : GuardBasis} {raw : CutTree}
    (actual : provideGuard K r = some (fee,raw)) :
    ∃ p : Tree, raw = StockLogicalBase.embed p ∧ guardMaterialPreview r = some (cost p) := by
  cases fee with
  | «variable» key i =>
    obtain ⟨_,literal,var,_⟩ := StockSourceGuardTotal.provide_variable_exact actual
    have sizes := StockLegacyNumericQuote.idShape r.negative r.goal
    exact ⟨_,literal,by simp [guardMaterialPreview,var,cost,sizes.1,sizes.2]⟩
  | finiteNatKit =>
    cases var : variableKey r.witness with
    | some key =>
      cases slot : StockLogicalInput23.keyIndex key (StockLogicalInput23.guardKeys r.context) with
      | none => simp [provideGuard,var,slot] at actual
      | some i =>
        by_cases selected : key.sort = r.sort ∧ r.goal[r.prefixLen+i]? = some (pos r.negative)
        · let p := StockLogicalBase.embed (StockCanonicalSpec.identity r.negative r.goal)
          by_cases ok : p.check r.context.length r.goal = true <;>
            simp [provideGuard,var,slot,selected,ok,p] at actual
        · simp [provideGuard,var,slot,selected] at actual
    | none =>
      by_cases sort : r.sort = .nat
      · cases success : K r with
        | none => simp [provideGuard,var,sort,success] at actual
        | some p =>
          by_cases check : p.check r.context.length r.goal = true
          · have chosen : p = raw := by simpa [provideGuard,var,sort,success,check] using actual
            exact numericMaterial var (chosen ▸ success)
          · simp [provideGuard,var,sort,success,check] at actual
      · simp [provideGuard,var,sort] at actual

theorem issuedMaterialPreview {R : Root} {k : Nat} {F : Frame} {g : Guard R k F}
    (b : GuardBody g) :
    ∃ p : Tree, b.body.erase = StockLogicalBase.embed p ∧
      guardMaterialPreview g.aperture.source = some (cost p) := by
  have actual : provideGuard K g.aperture.source = some (b.tariff,b.raw) := by
    simpa [StockLazyLogicalPlan.SealedHead.serveGuard,StockLazyLogicalPlan.SealedHead.admitGuard,
      g.aperture.original] using b.issued
  obtain ⟨p,raw,quote⟩ := exactGuardMaterial actual
  exact ⟨p,b.rawExact.trans raw,quote⟩

#print axioms guardMaterialPreview
#print axioms issuedMaterialPreview
end StockLazyUnifiedFront.ScopeCredit

