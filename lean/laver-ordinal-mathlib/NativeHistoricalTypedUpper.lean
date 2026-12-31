import FiniteOrderAnalysis.Internal.ApertureHeightSup
import NativeHistoricalExactReceipts
import NativeNumericalChartUpper
import NativeReaderNormalization
import NativeChronologicalCoverage

/-! Direct same-grade upper bound for actual closed raw typed roots.
The proof uses the typed source's own arithmetic derivation of the
literal padded comparator, not the graded clock's rank bound. -/
namespace NativeLongAsk.HistoricalQuietGraph
open NativeLongAsk NativeOrderAssembly NativeFiniteActorLD NativeLazyReceipt.Semantic
open NativeLongAsk.FinitePlan.Numeric NativeLongAsk.FinitePlan.Numeric.HistoricalCodec
open NativeConcreteOrdinal NativeCalibration NativeNumericalChartUpper
open NativeMarkerClassIso Aperture Aperture.Bridge Aperture.Code Aperture.MarkerAddress
open Aperture.Levels Z3Source Ordinal
noncomputable section

def presentRelation {k : Nat} (i : Present k) : Nat → Nat → Prop :=
  fun x y=>test i.code x y=1

instance presentWO {k : Nat} (i : Present k) : IsWellOrder Nat (presentRelation i) where
  wf := Aperture.Tier.Source.Target.wellFounded i.toInput
  trichotomous a b h k := by
    rcases i.linear a b with e|e|e
    · exact e
    · exact False.elim (h e)
    · exact False.elim (k e)

def gradeNorm (k : Nat) : Ordinal.{0} :=
  ⨆ i : Present k, Ordinal.type (presentRelation i)

def fullPresent (k q : Nat) (p : Pf)
    (hp : infer (Ctx.empty k) p =
      some ⟨[],[WO (Formula.formula (beforeCodePR markerNative q))]⟩) : Present k where
  code := beforeCodePR markerNative q
  proof := p
  checked := hp
  binary y x := by rw [beforeCodeExact]; split <;> simp
  irreflexive x := by rw [beforeCodeExact,beforeCode_irrefl]; decide
  transitive := by
    intro x y z hxy hyz
    apply (relationExact markerNative q x z).2
    exact beforeCode_trans markerNative q x y z ((relationExact _ _ _ _).1 hxy)
      ((relationExact _ _ _ _).1 hyz)
  linear x y := by
    rcases beforeCode_linear markerNative q x y with e|e|e
    · exact .inl e
    · exact .inr (.inl ((relationExact _ _ _ _).2 e))
    · exact .inr (.inr ((relationExact _ _ _ _).2 e))

theorem typedActualChartUpper {k : Nat} (hk : 2 ≤ k) (t : Term) (a : Ty)
    (ht : RawTypedFwd k (fun _=>0) [] t a) (hs : tmScoped 0 0 t) :
    ∃ q : State, LiteralSourceTrace (HistoricalCodec.tCode t) (stateCode q) ∧
      ∃ i : Present k, i.code = beforeCodePR markerNative (stateCode q) ∧
      rootRank source q < Ordinal.type (presentRelation i) := by
  obtain ⟨u,hu,hn,ha⟩ := NativeQuery.ReaderNormalization.initialReceipt hk t a ht hs
  let q : State := ⟨u,ha,fun ⟨v,hv⟩=>hn v hv⟩
  obtain ⟨p,hp⟩ := rawHistoricalRootStock hk t a ht hs u hu
  let i := fullPresent k (stateCode q) p hp
  obtain ⟨e⟩ := literalChartEmbedding historicalExactReceipts q
  let e' : RelEmbedding
      (classLt (Compile.compute source q CompileCanary.seed).board.good
        (allCompiledStair source q)) (presentRelation i) := e
  refine ⟨q,hu,i,rfl,?_⟩
  exact lt_of_lt_of_le (rootRankLTChart source q) (e'.ordinal_type_le)

theorem typedActualChartNormBound {k : Nat} (hk : 2 ≤ k) (t : Term) (a : Ty)
    (ht : RawTypedFwd k (fun _=>0) [] t a) (hs : tmScoped 0 0 t) :
    ∃ q : State, LiteralSourceTrace (HistoricalCodec.tCode t) (stateCode q) ∧
      rootRank source q < gradeNorm k := by
  obtain ⟨q,hq,i,hi,h⟩ := typedActualChartUpper hk t a ht hs
  exact ⟨q,hq,lt_of_lt_of_le h (Ordinal.le_iSup
    (fun i : Present k=>Ordinal.type (presentRelation i)) i)⟩


/-- All independently typed designated roots, using an accepted finite
initial trace to that actual selected-quiet state. -/
def GradeRoot (k : Nat) (q : State) : Prop :=
  ∃ t : Term, ∃ a : Ty, RawTypedFwd k (fun _=>0) [] t a ∧
    tmScoped 0 0 t ∧ LiteralSourceTrace (HistoricalCodec.tCode t) (stateCode q)

theorem gradeRootEmbedding {k : Nat} (hk : 2 ≤ k) (q : State) (h : GradeRoot k q) :
    ∃ i : Present k, Nonempty (RelEmbedding
      (classLt (Compile.compute source q CompileCanary.seed).board.good
        (allCompiledStair source q)) (presentRelation i)) := by
  obtain ⟨t,a,ht,hs,htrace⟩ := h
  obtain ⟨p,hp⟩ := rawHistoricalRootStock hk t a ht hs q.val htrace
  let i := fullPresent k (stateCode q) p hp
  obtain ⟨e⟩ := literalChartEmbedding historicalExactReceipts q
  exact ⟨i,⟨e⟩⟩

theorem gradeRootNormStrict {k : Nat} (hk : 2 ≤ k) (q : State)
    (h : GradeRoot k q) : rootRank source q < gradeNorm k := by
  obtain ⟨i,⟨e⟩⟩ := gradeRootEmbedding hk q h
  exact lt_of_lt_of_le (rootRankLTChart source q)
    (le_trans e.ordinal_type_le (Ordinal.le_iSup
      (fun i : Present k=>Ordinal.type (presentRelation i)) i))

#print axioms gradeRootEmbedding
#print axioms gradeRootNormStrict


instance presentDecidable {k : Nat} (i : Present k) : DecidableRel (presentRelation i) :=
  fun a b => inferInstanceAs (Decidable (test i.code a b=1))

def actualObserver : ChronologicalObserver source where
  queryAt := queryAt
  edge := fun q n h=>⟨n,queryAtMacro q n h⟩

/-- The remaining compiler obligation is precisely terminal correctness
of a same-grade actual reader for each certified input order.
No rank or norm conclusion is part of that obligation. -/
theorem gradeCalibrationOfCompiler {k : Nat} (hk : 2 ≤ k)
    (compile : ∀ i : Present k, ∃ q : State, GradeRoot k q ∧
      TerminalFailure actualObserver (presentRelation i) q) :
    (⨆ q : {q : State // GradeRoot k q}, rootRank source q.val) = gradeNorm k := by
  apply actualCertifiedGradeCalibration source (GradeRoot k)
    (fun i : Present k=>presentRelation i) presentWO (gradeNorm k) rfl
    (fun q h=>gradeRootEmbedding hk q h)
  intro i
  obtain ⟨q,hq,hok⟩ := compile i
  exact ⟨coverageOfTerminalFailure actualObserver (presentRelation i) q hok,q,hq,
    ⟨[],ObservedTrace.root⟩⟩

#print axioms gradeCalibrationOfCompiler

#print axioms presentWO
#print axioms typedActualChartUpper
#print axioms typedActualChartNormBound
end
end NativeLongAsk.HistoricalQuietGraph
