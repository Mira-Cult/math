import SourceProofTransport.Source.StockPreparedTheorySource
import SourceProofTransport.Source.StockPreparedReady

/-! Finish an actual source Ext from its one genuine lower diagonal
dispatch. No premise supplies the Ext proof or its acceptance. -/
namespace StockExtPreparedReady
open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal
open StockTheoryLeafEnvelope
open StockTermRelationBuckets StockBucketOrderedFill StockPreparedReady
open StockIndexedCutTree (Frame bracket)

theorem exactDispatchSeal {R : Root} {path : Site} (s : Sealed R path) :
    ∃ q : Sealed s.request.root s.request.sourcePath,
      q.request = s.request ∧ «seal» s.request.root s.request.sourcePath = some q := by
  have h := StockPreparedTheorySource.reserveSame s
  have out : («seal» s.request.root s.request.sourcePath).isSome = true := by
    unfold «seal»
    split
    · rename_i e
      rw [h] at e
      contradiction
    · rfl
  let q' := («seal» s.request.root s.request.sourcePath).get out
  have eq := Option.eq_some_of_isSome out
  have read : reserve s.request.root s.request.sourcePath = some q'.request := q'.issued
  have same : q'.request = s.request := Option.some.inj (read.symm.trans h)
  exact ⟨q',same,eq⟩

/-- The authentic lower dispatch and ordered typed pick suffice.
The root audit follows from the scoped exterior shape, not a premise
about the result of makeExt or prepareStart. -/
theorem finishes {R : Root} {path : Site} (s : Sealed R path) (t : SortTy)
    (rule : s.request.rule = .ext t) (F : Frame) (roof : bracket F = s.request.target)
    (wellRoot : well s.request.context.length s.request.target = true)
    {D : List Done}
    (dispatchOK : dispatch s.request.context.length s.request.context.length
        [StockExtPrepareOne.single t s.request.target] =
      some (D,jobsFrom 0 [StockExtPrepareOne.single t s.request.target]))
    (lower : Picks s.request.context.length D 0 [StockExtPrepareOne.single t s.request.target]) :
    ∃ p, p.audit s.request.context.length s.request.target = true ∧
      construct s StockAllTheoryDirect.knownTheory =
        some ⟨s.request,StockLogicalBase.embed p⟩ ∧
      (prepareStart s StockAllTheoryDirect.knownTheory F roof).isSome = true := by
  let r := s.request
  let C := r.target
  let k := r.context.length
  let d := StockExtPrepareOne.single t C
  let X := StockBucketTheoryKits.extPlan (nominal r.scope) t C
  obtain ⟨shape,roster⟩ := StockPreparedTheorySource.extSomePrepared s t rule
  obtain ⟨u,fill,check⟩ := fillExact D shape 0 [] lower
  have put : fillPinned D k C X (jobsFrom 0 [d]) = some (u,[]) := by
    simpa only [List.append_nil] using fill
  have audit : u.audit k C = true := Bool.and_eq_true_iff.mpr ⟨wellRoot,check⟩
  have solved : solveRootSketch k k C X = some u := by
    change collect k C X = some [d] at roster
    change dispatch k k [d] = some (D,jobsFrom 0 [d]) at dispatchOK
    simp [solveRootSketch,roster,dispatchOK,put,audit]
  obtain ⟨n,q,_,inf,view⟩ := StockTheorySourceView.ownView s
  have p : n.proof = .ext t :=
    StockTheorySourceView.extOrigin (view.sourceRule.trans (congrArg some rule))
  have si : infer r.context (.ext t) = some r.originalSequent := by
    change infer s.request.context (.ext t) = some s.request.originalSequent
    rw [view.context,view.originalSequent,← p]
    exact inf
  have sq : r.originalSequent = ⟨[],[extFormula t]⟩ := by
    unfold infer at si
    split at si
    · exact (Option.some.inj si).symm
    · contradiction
  have original : infer r.context (.ext t) = some ⟨[],[extFormula t]⟩ :=
    si.trans (congrArg some sq)
  have canonical : C = StockNominalShells.bracket (nominal r.scope) r.context ⟨[],[extFormula t]⟩ := by
    change s.request.target = _
    rw [← sq,show r.originalSequent = q from view.originalSequent]
    exact view.roof
  obtain ⟨sealed,requestEq,reseal⟩ := exactDispatchSeal s
  have accept' : accept sealed ⟨sealed.request,StockLogicalBase.embed u⟩ = true := by
    have h : (StockLogicalBase.embed u).audit k C = true := embedAudit audit
    unfold accept
    simp [requestEq,h,C,k,r]
  have make : StockBucketTheoryKits.makeExt sealed = some ⟨r,StockLogicalBase.embed u⟩ := by
    simp only [StockBucketTheoryKits.makeExt,requestEq,rule]
    change (if r.originalSequent ≠ ⟨[],[extFormula t]⟩ ∨
        infer r.context (.ext t) ≠ some ⟨[],[extFormula t]⟩ ∨
        C ≠ StockNominalShells.bracket (nominal r.scope) r.context ⟨[],[extFormula t]⟩
      then none else (solveRootSketch k k C X).bind (fun p => StockBucketTheoryKits.sealResult sealed p)) =
      some ⟨r,StockLogicalBase.embed u⟩
    have clean : ¬(r.originalSequent ≠ ⟨[],[extFormula t]⟩ ∨
        infer r.context (.ext t) ≠ some ⟨[],[extFormula t]⟩ ∨
        C ≠ StockNominalShells.bracket (nominal r.scope) r.context ⟨[],[extFormula t]⟩) := by
      simp [sq,original,canonical]
    rw [ite_eq_right clean,solved]
    change StockBucketTheoryKits.sealResult sealed u = _
    have own : StockBucketTheoryKits.sealResult sealed u =
        some ⟨sealed.request,StockLogicalBase.embed u⟩ := by
      unfold StockBucketTheoryKits.sealResult
      rw [ite_eq_left accept']
    rw [own,requestEq]
  have known : StockAllTheoryDirect.knownTheory s.request = some ⟨r,StockLogicalBase.embed u⟩ := by
    simp [StockAllTheoryDirect.knownTheory,rule,StockBucketTheoryKits.kit,reseal,requestEq,make]
  have checked := (readyFromProvider s roof audit known).1
  exact ⟨u,audit,checked,by rw [prepareStartIff,checked]; rfl⟩

end StockExtPreparedReady
