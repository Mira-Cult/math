import SourceProofTransport.Source.StockHigherSetQuantCases
import SourceProofTransport.Source.StockHigherSetMemAtom
import SourceProofTransport.Source.StockHigherScopedOperandSolve

/-! All authored matrices at arbitrary finite sort in a typed signed
changed-set frame. Statements apply to the actual unmodified prepare and
recursive proof-only solve; substitution of any historical batch policy
is not assumed. -/
namespace StockHigherSetCovTotal
open Z3Source RichGentzen RichGentzen.Signed StockSetMatrixCov
open StockHigherSetFrameBasis StockHigherSetEqAtom StockHigherSetPropCases
open StockHigherSetQuantCases StockHigherSetMemAtom StockBucketOrderedFill

theorem preparation {k : Nat} (a : Fm) : Hyp k a := by
  induction a with
  | bot => exact exactBot
  | eq s a b =>
    intro c C H i j G w h
    obtain ⟨p,rs,out,shape,each⟩ := exactEq G w h
    exact ⟨p,rs,out,shape,fun q hit => StockHigherScopedOperand.legacy (each q hit)⟩
  | mem s a b => intro c C H i j G w h; exact exactMem G w h
  | neg a ih => exact exactNeg ih
  | and a b ih jh => exact exactAnd ih jh
  | imp a b ih jh => exact exactImp ih jh
  | or a b ih jh => exact exactOr ih jh
  | all s a ih => exact exactAll ih
  | ex s a ih => exact exactEx ih

theorem render {k : Nat} {C : Br} {p : Plan} {rs}
    (hk : 1 < k) (root : well k C = true) (shape : Shape k k C p rs)
    (each : ∀ q ∈ rs, StockHigherScopedOperand.Code k q) :
    ∃ t, solve k C p = some t ∧ t.audit k C = true := by
  let next := fun (q : StockSealedRelationTermSelf.Request) =>
    if q.sort.level < k then StockSealedRelationTermSelf.solve k q else none
  have typed := StockShapeWell.each shape root
  have all : ∀ q ∈ rs, ∃ u, next q = some u ∧ u.audit k q.roof = true := by
    intro q present
    have level := StockBucketRosterProof.lowerOfRoster (shapeRoster shape) q present
    obtain ⟨u,out,good⟩ := StockHigherScopedOperandSolve.solveOne hk level
      (typed q present) (each q present)
    exact ⟨u,by simp [next,level,out],good⟩
  obtain ⟨t,out,checked⟩ := StockExtUniformRecursive.filled shape next all
  have audit : t.audit k C = true := Bool.and_eq_true_iff.mpr ⟨root,checked⟩
  exact ⟨t,by unfold solve; change (StockSealedRelationTermSelf.fill next C p).bind _ = _; simp [out,audit],audit⟩

theorem all {k : Nat} {c : Ctx} {C : Br} {H : Frame} {a : Fm} {i j : Nat}
    (G : Good k c C H) (root : well k C = true) (wf : a.wf c = true)
    (h : Slots H a C i j) :
    ∃ p t, prepare H a C i j = some p ∧ solve k C p = some t ∧ t.audit k C = true := by
  obtain ⟨p,rs,out,shape,each⟩ := preparation a G wf h
  obtain ⟨t,done,checked⟩ := render G.minimum root shape each
  exact ⟨p,t,out,done,checked⟩

end StockHigherSetCovTotal
