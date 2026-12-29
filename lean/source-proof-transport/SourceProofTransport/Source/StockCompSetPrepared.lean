import SourceProofTransport.Source.StockHigherSetCovTotal
import SourceProofTransport.Source.StockHigherSetInitialGood
import SourceProofTransport.Source.StockCompGoodRosters
import SourceProofTransport.Source.StockCompCanonicalDirect

/-! The four actual needs of any original higher-sort Comp rule, with
strictly typed, frozen child rosters. No external Good assumption. The
historical shared bucket renderer still needs the scheduling theorem. -/
namespace StockCompSetPrepared
open Z3Source RichGentzen RichGentzen.Signed StockGroundTarget
open StockTheoryLeafEnvelope (Root Request Sealed nominal)
open StockCompSourceEntrance StockCompGoodRosters
open StockCompCanonicalDirect (Code Need)
open StockHigherSetFrameBasis StockHigherSetInitialGood
open StockHigherSetCovTotal StockHigherSetPropCases StockHigherSetEqAtom
open StockSetMatrixCov (Frame Plan)
open StockSealedRelationTermSelf (Desc Sketch)
open StockBucketOrderedFill
open Lean in
local macro "compImpl(" t:ident ")" : term => do
  pure (← StockCompCanonicalDirect.internalIdent t.getId)

def sign (r : Request) (t : SortTy) (a : Fm) : Desc :=
  .read (x r (.set t) a) (y r (.set t) a) 11

def need (r : Request) (t : SortTy) (a : Fm) (v : Bool) : StockSealedRelationTermSelf.Request :=
  let d := sign r t a
  ⟨.set t,.good,(if v then .trans d (.sym d) else .trans (.sym d) d),Lo r (.set t) a v,0⟩

theorem needTyped {r : Request} {t : SortTy} {a : Fm} (h : Original r (.set t) a) (v : Bool) :
    StockHigherScopedOperand.Code r.context.length (need r t a v) ∧
    well r.context.length (need r t a v).roof = true ∧ (need r t a v).sort.level < r.context.length := by
  obtain ⟨tx,ty,wf,_⟩ := scopes h v
  have xy : StockScopedDescMove.Scoped r.context.length (.set t) (Lo r (.set t) a v) 0 (sign r t a)
      (x r (.set t) a) (y r (.set t) a) := .read tx ty (exactPorts r (.set t) a v).2.1
  have out : StockHigherScopedOperand.Bound r.context.length (.set t) (Lo r (.set t) a v)
      (need r t a v).d (u r (.set t) a v) (u r (.set t) a v) := by
    cases v
    · exact StockScopedDescMove.Scoped.trans (.sym xy) xy
    · exact StockScopedDescMove.Scoped.trans xy (.sym xy)
  have d : StockSealedRelationTermSelf.goal (need r t a v).sort (need r t a v).mode
      (u r (.set t) a v) (u r (.set t) a v) = some (E.guard (.set t) (u r (.set t) a v)) := by
    change StockSealedRelationTermSelf.goal (.set t) .good _ _ = _
    simp [StockSealedRelationTermSelf.goal, E.guard]
  exact ⟨⟨_,_,E.guard (.set t) (u r (.set t) a v),out,d,rfl⟩,wf,Nat.lt_of_succ_lt h.level⟩

theorem localPrep {R : Root} {path : Site} (s : Sealed R path) {t : SortTy} {a : Fm}
    (h : Original s.request (.set t) a) (v : Bool) :
    let r := s.request
    let U := Hi r (.set t) a v
    ∃ p rs, compImpl(covDirection) r (.set t) a (x r (.set t) a) (y r (.set t) a) v U 11 3 0 =
      some (.request (.set U p)) ∧ Shape r.context.length r.context.length U p rs ∧
      well r.context.length U = true ∧ ∀ r' ∈ rs, StockHigherScopedOperand.Code r.context.length r' := by
  let r := s.request
  let X := x r (.set t) a
  let Y := y r (.set t) a
  let U := Hi r (.set t) a v
  obtain ⟨tx,ty,_,wf⟩ := scopes h v
  obtain ⟨_,_,cross0,posA,negA⟩ := exactPorts r (.set t) a v
  obtain ⟨B,e⟩ := inherited r (.set t) a v
  have min : 1 < r.context.length := by have g := h.level; change t.level+2 < r.context.length at g; omega
  obtain ⟨H,start,G⟩ := startGood s h.ports.table min e cross0 tx ty
  let N := if v then H.rev else H
  have G' : Good r.context.length (r.context.push (.set t)) U N := by
    cases v
    · exact G
    · exact G.rev
  obtain ⟨HA,HH,_,HL,HR,_⟩ := StockHigherSetInitialNat.startNat h.ports.table min e cross0
  have same : HA = H := Option.some.inj (HH.symm.trans start)
  subst HA
  have pX : bodyX r (.set t) a v = form N.namesL a := by
    have goal := StockGroundSource.formOpen (nominal r.scope) (StockIndPrepareTotal.groundNominal r) (.set t)
      (l r (.set t) a v) (by cases v <;> trivial) a
    rw [← StockNatCovBinders.pushEq] at goal
    cases v
    · change bodyX r (.set t) a false = form H.namesL a
      rw [HL]
      exact goal
    · change bodyX r (.set t) a true = form H.namesR a
      rw [HR]
      exact goal
  have pY : bodyY r (.set t) a v = form N.namesR a := by
    have goal := StockGroundSource.formOpen (nominal r.scope) (StockIndPrepareTotal.groundNominal r) (.set t)
      (u r (.set t) a v) (by cases v <;> trivial) a
    rw [← StockNatCovBinders.pushEq] at goal
    cases v
    · change bodyY r (.set t) a false = form H.namesR a
      rw [HR]
      exact goal
    · change bodyY r (.set t) a true = form H.namesL a
      rw [HL]
      exact goal
  have ports : Slots N a U 3 0 := by
    refine ⟨?_,?_⟩
    · change U[3]? = some (pos (form N.namesL a))
      rwa [← pX]
    · change U[0]? = some (neg (form N.namesR a))
      rwa [← pY]
  obtain ⟨p,rs,c,shape,each⟩ := preparation a G' h.body ports
  refine ⟨p,rs,?_,shape,wf,each⟩
  change (StockSetMatrixCov.start r (.set t) X Y U 11).bind _ = _
  change StockSetMatrixCov.start r (.set t) X Y U 11 = some H at start
  rw [start]
  change (StockSetMatrixCov.prepare N a U 3 0).bind _ = _
  rw [c]
  rfl

theorem material {R : Root} {path : Site} (s : Sealed R path) {t : SortTy} {a : Fm}
    (h : Original s.request (.set t) a) (v : Bool) :
    let r := s.request
    let U := Hi r (.set t) a v
    ∃ p g m, compImpl(covDirection) r (.set t) a (x r (.set t) a) (y r (.set t) a) v U 11 3 0 =
      some (.request (.set U p)) ∧
      StockSealedRelationTermSelf.solve r.context.length (need r t a v) = some g ∧
      StockSetMatrixCov.solve r.context.length U p = some m ∧
      g.audit r.context.length (Lo r (.set t) a v) = true ∧ m.audit r.context.length U = true := by
  have min : 1 < s.request.context.length := by have l := h.level; change t.level+2 < _ at l; omega
  obtain ⟨d,b,lower⟩ := needTyped h v
  obtain ⟨g,ge,kg⟩ := StockHigherScopedOperandSolve.solveOne min lower b d
  obtain ⟨p,rs,prep,shape,wf,each⟩ := localPrep s h v
  obtain ⟨m,me,km⟩ := render min wf shape each
  exact ⟨p,g,m,prep,ge,me,kg,km⟩

end StockCompSetPrepared
