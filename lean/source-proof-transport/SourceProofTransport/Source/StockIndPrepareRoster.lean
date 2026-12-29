import SourceProofTransport.Source.StockIndPrepareTotal
import SourceProofTransport.Source.StockPreparedTheorySource

/-! Projection-only source roster; large stationary draft trees are
never evaluated to identify either original covariance callback. -/
set_option maxHeartbeats 65000
set_option pp.maxSteps 380
namespace StockIndPrepareRoster
open Z3Source RichGentzen RichGentzen.Signed
open StockIndMatrixEnvelope StockIndCovFrameWitness StockIndPrepareTotal StockGroundTarget
open StockPALeavesSymbolicThree (impF impT rightF leftT testBody invMatrix stepBody)
open StockPALeavesSymbolicSix (stepRaw rightT)
open StockTheoryLeafEnvelope (Request nominal Sealed Root)

theorem someBlueprint (r : Request) (φ : Fm) (rule : r.rule = .ind φ)
    (original : r.originalSequent = ⟨[],[indFormula φ]⟩)
    (source : infer r.context (.ind φ) = some r.originalSequent)
    (roof : r.target = StockNominalShells.bracket (nominal r.scope) r.context r.originalSequent) :
    let P := form (enter (nominal r.scope) .nat) φ
    let S := form (enter (nominal r.scope) .nat) φ.substSucc
    let Z := form (nominal r.scope) (φ.subst .nat 0 (.num .zero))
    ∃ T, prepare r = some (blueprint r φ P S Z T) := by
  let ν := nominal r.scope
  let P := form (enter ν .nat) φ
  let S := form (enter ν .nat) φ.substSucc
  let Z := form ν (φ.subst .nat 0 (.num .zero))
  let W := E.abs 0 (WBody P)
  let C := neg (E.induct W)::invRoof r P S Z
  have base : instBody P .zero = Z := groundBase ν (groundNominal r) φ
  have avail := stepSome ν (groundNominal r) φ C
  let T := (stepCase ν P S C).get avail
  have hs : stepCase ν P S C = some T := Option.eq_some_of_isSome avail
  have hk := blueprintHeaders r φ P S Z T r.context.length
  refine ⟨T,?_⟩
  have originalSource : infer r.context (.ind φ) = some ⟨[],[indFormula φ]⟩ := source.trans (congrArg some original)
  have originalRoof : r.target = StockNominalShells.bracket ν r.context ⟨[],[indFormula φ]⟩ :=
    roof.trans (congrArg (StockNominalShells.bracket ν r.context) original)
  have valid : ¬ (r.originalSequent ≠ ⟨[],[indFormula φ]⟩ ∨
      infer r.context (.ind φ) ≠ some ⟨[],[indFormula φ]⟩ ∨
      r.target ≠ StockNominalShells.bracket ν r.context ⟨[],[indFormula φ]⟩) := by
    simp [original,originalSource,originalRoof]
  unfold prepare
  rw [rule]
  change (if r.originalSequent ≠ ⟨[],[indFormula φ]⟩ ∨
      infer r.context (.ind φ) ≠ some ⟨[],[indFormula φ]⟩ ∨
      r.target ≠ StockNominalShells.bracket ν r.context ⟨[],[indFormula φ]⟩
    then none else
    if instBody P .zero ≠ Z then none else
    (stepCase ν P S C).bind (fun T =>
      if decide ((blueprint r φ P S Z T).holes.length = 2) &&
        (blueprint r φ P S Z T).holes.all (fun h => h.work.valid r.context.length)
      then some (blueprint r φ P S Z T) else none)) = some (blueprint r φ P S Z T)
  simp only [ite_eq_right valid,base,ite_eq_right (show ¬ Z ≠ Z from fun h => h rfl),
    hs,Option.bind,hk.1,hk.2,decide_true,Bool.and_true,ite_true]


def pair (r : Request) (φ : Fm) (P S Z : E) (rev : Bool) : Cov :=
  let C := neg (E.invariant (.abs 0 (WBody P))) :: invRoof r P S Z
  let W := E.abs 0 (WBody P)
  let raw := invMatrix W
  let a := E.p 0 (bound C)
  let D := neg (.all 0 (E.plug a 1 raw)) :: C
  let b := E.p 0 (bound D)
  dirCov r φ P (if rev then b else a) (if rev then a else b) a b rev (pairCtx P a b rev D)


/-- The two origins depend only on nominal names and the signed roof;
the zeroth/base, step and passive side literals are intentionally absent. -/
theorem blueprintWorks (r : Request) (φ : Fm) (P S Z : E) (T : Tree) :
    (blueprint r φ P S Z T).holes.map SiteHole.work =
      [pair r φ P S Z false,pair r φ P S Z true] := by
  simp only [blueprint,invCase,gImpF,gImpT,gAndF,one,two,attach,ready,
    directionOwnsExactHole,List.map_cons,List.map_nil,List.cons_append,List.nil_append,
    List.append_nil]
  rfl

theorem actualWorks {R : Root} {path : Site} (s : Sealed R path) (p : Prepared s.request)
    (φ : Fm) (rule : s.request.rule = .ind φ) :
    let ν := nominal s.request.scope
    let P := form (enter ν .nat) φ
    let S := form (enter ν .nat) φ.substSucc
    let Z := form ν (φ.subst .nat 0 (.num .zero))
    p.plan.holes.map SiteHole.work =
      [pair s.request φ P S Z false, pair s.request φ P S Z true] := by
  obtain ⟨N,q,_,inferQ,view⟩ := StockTheorySourceView.ownView s
  have owner : N.proof = .ind φ :=
    StockTheorySourceView.indOrigin (view.sourceRule.trans (congrArg some rule))
  have src : infer s.request.context (.ind φ) = some s.request.originalSequent := by
    rw [view.context,view.originalSequent,← owner]
    exact inferQ
  have sq : s.request.originalSequent = ⟨[],[indFormula φ]⟩ := by
    unfold infer at src
    split at src
    · exact (Option.some.inj src).symm
    · contradiction
  have roof : s.request.target =
    StockNominalShells.bracket (nominal s.request.scope) s.request.context s.request.originalSequent := by
    rw [view.originalSequent]
    exact view.roof
  obtain ⟨T, exactDraft⟩ := someBlueprint s.request φ rule sq src roof
  have plan := Option.some.inj (p.issued.symm.trans exactDraft)
  simp only
  rw [plan]
  exact blueprintWorks _ _ _ _ _ _

end StockIndPrepareRoster
