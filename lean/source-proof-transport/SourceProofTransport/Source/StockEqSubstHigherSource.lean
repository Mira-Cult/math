import SourceProofTransport.Source.StockEqSubstSourcePorts
import SourceProofTransport.Source.StockHigherSetInitialGood
import SourceProofTransport.Source.StockHigherSetCovTotal
import SourceProofTransport.Source.StockBucketTheoryKits

/-! Scope-natural original higher EqSubst. Exact authored equation,
subject and output positions and typed lower obligations. -/
namespace StockEqSubstHigherSource
open Z3Source RichGentzen RichGentzen.Signed
open StockTheoryLeafEnvelope StockEqSubstSourcePorts StockFiniteFormulaType
open StockHigherSetFrameBasis StockHigherSetCovTotal StockHigherSetEqAtom
open StockSetMatrixCov (Plan)
open StockBucketOrderedFill
open StockGroundSource (formSubst)

def anchor (r : Request) := r.ports.length-3

theorem channels {r : Request} {x y : Tm} {v : SortTy} {a : Fm} (h : Original r v x y a) :
    let n := anchor r
    let ν := nominal r.scope
    let e := (tail v x y a ν n)
    r.ports[n]? = e[0]? ∧ r.ports[n+1]? = e[1]? ∧ r.ports[n+2]? = e[2]? ∧
      r.target[n]? = some (pos (.equality v (obj ν x) (obj ν y))) ∧
      r.target[n+1]? = some (pos (form ν (a.subst v 0 x))) ∧
      r.target[n+2]? = some (neg (form ν (a.subst v 0 y))) := by
  obtain ⟨P,G⟩ := h.tags
  let ν := nominal r.scope
  let e := tail v x y a ν P.length
  have idx : anchor r = P.length := by
    unfold anchor
    rw [G,List.length_append]
    change P.length+3-3 = P.length
    omega
  let E0 : Port := ⟨P.length,.equalityInput,.left 0,pos (.equality v (obj ν x) (obj ν y))⟩
  let E1 : Port := ⟨P.length+1,.subjectInput,.left 1,pos (form ν (a.subst v 0 x))⟩
  let E2 : Port := ⟨P.length+2,.result,.right 0,neg (form ν (a.subst v 0 y))⟩
  have A0 : E0 ∈ r.ports := by rw [G]; exact List.mem_append_right P (List.Mem.head _)
  have A1 : E1 ∈ r.ports := by rw [G]; exact List.mem_append_right P (List.Mem.tail _ (List.Mem.head _))
  have A2 : E2 ∈ r.ports := by rw [G]; exact List.mem_append_right P (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  dsimp only
  rw [idx]
  refine ⟨?_,?_,?_,(StockIndOriginalGuardTable.physical h.table A0).2,
    (StockIndOriginalGuardTable.physical h.table A1).2,(StockIndOriginalGuardTable.physical h.table A2).2⟩
  · rw [← Nat.add_zero P.length,G,StockPreparedNatPair.hereOrOld]
    rfl
  · rw [G,StockPreparedNatPair.hereOrOld]
  · rw [G,StockPreparedNatPair.hereOrOld]

theorem localScope {R : Root} {path : Site} (s : Sealed R path) (t : SortTy)
    (x y : Tm) (a : Fm) (rule : s.request.rule = .eqSubst (.set t) x y a)
    (hk : 1 < s.request.context.length) :
    let r := s.request
    ∃ p rs u, StockBucketTheoryKits.makeEq s =
      (StockTermRelationBuckets.solveRootSketch r.context.length r.context.length r.target p).bind
        (StockBucketTheoryKits.sealResult s) ∧
      Shape r.context.length r.context.length r.target p rs ∧
      (∀ v ∈ rs, StockHigherScopedOperand.Code r.context.length v) ∧
      StockSetMatrixCov.eqSubst s = some u ∧ u.audit r.context.length r.target = true := by
  let r := s.request
  let k := r.context.length
  let C := r.target
  let n := anchor r
  let ν := nominal r.scope
  let X := obj ν x
  let Y := obj ν y
  have h := source s (.set t) x y a rule
  obtain ⟨p0,p1,p2,at0,at1,at2⟩ := channels h
  have fi := StockSourceRoofWell.frame r.context ν (StockKnownNumberTotal.nominalGround r.scope)
  have tx := fi.obj hk h.left
  have ty := fi.obj hk h.right
  have root := StockSourceRoofWell.issued s hk
  obtain ⟨H,init,good⟩ := StockHigherSetInitialGood.startGood s h.table hk (P := []) rfl at0 tx ty
  obtain ⟨H',init',_,Hleft,Hright,_⟩ := StockHigherSetInitialNat.startNat h.table hk (P := []) rfl at0
  have same : H' = H := Option.some.inj (init'.symm.trans init)
  subst H'
  have fx := (Z3Source.OpenWf.tm_has x r.context (.set t)).mp h.left
  have fy := (Z3Source.OpenWf.tm_has y r.context (.set t)).mp h.right
  have left : form ν (a.subst (.set t) 0 x) = form H.namesL a := by
    rw [Hleft,StockNatCovBinders.pushEq]
    exact formSubst ν 0 x a fx.2
  have right : form ν (a.subst (.set t) 0 y) = form H.namesR a := by
    rw [Hright,StockNatCovBinders.pushEq]
    exact formSubst ν 0 y a fy.2
  have ports : Slots H a C (n+1) (n+2) := by
    constructor
    · change C[n+1]? = some (pos (form H.namesL a))
      rwa [← left]
    · change C[n+2]? = some (neg (form H.namesR a))
      rwa [← right]
  obtain ⟨p,rs,prep,shape,each⟩ := preparation a good h.matrix ports
  obtain ⟨u,solved,audit⟩ := render hk root shape each
  refine ⟨p,rs,u,?_,shape,each,?_,audit⟩
  · unfold StockBucketTheoryKits.makeEq
    dsimp only
    rw [rule]
    simp only [← show n = s.request.ports.length-3 from rfl]
    change s.request.ports[n]? = some ⟨n,.equalityInput,.left 0,pos (.equality (.set t) X Y)⟩ at p0
    change s.request.ports[n+1]? = some ⟨n+1,.subjectInput,.left 1,pos (form ν (a.subst (.set t) 0 x))⟩ at p1
    change s.request.ports[n+2]? = some ⟨n+2,.result,.right 0,neg (form ν (a.subst (.set t) 0 y))⟩ at p2
    rw [p0,p1,p2]
    change (if Purpose.equalityInput ≠ Purpose.equalityInput ∨ Purpose.subjectInput ≠ Purpose.subjectInput ∨
       Purpose.result ≠ Purpose.result ∨ n ≠ n ∨ n+1 ≠ n+1 ∨ n+2 ≠ n+2 then none else _) = _
    rw [ite_eq_right (by simp)]
    change (StockSetMatrixCov.start r (.set t) X Y C n).bind _ = _
    change StockSetMatrixCov.start r (.set t) X Y C n = some H at init
    rw [init]
    change (StockSetMatrixCov.prepare H a C (n+1) (n+2)).bind _ = _
    change StockSetMatrixCov.prepare H a C (n+1) (n+2) = some p at prep
    rw [prep]
    rfl
  · unfold StockSetMatrixCov.eqSubst
    dsimp only
    rw [rule]
    change (StockSetMatrixCov.start r (.set t) X Y C n).bind _ = _
    change StockSetMatrixCov.start r (.set t) X Y C n = some H at init
    rw [init]
    change (StockSetMatrixCov.prepare H a C (n+1) (n+2)).bind _ = _
    change StockSetMatrixCov.prepare H a C (n+1) (n+2) = some p at prep
    rw [prep]
    exact solved

end StockEqSubstHigherSource
