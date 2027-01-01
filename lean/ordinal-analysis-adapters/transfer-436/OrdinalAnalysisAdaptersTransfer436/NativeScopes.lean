import LaverConcreteCapabilities
import NativeAnnotatedChartCapabilities
import LaverOrdinalAnalysisAdapter
import OrdinalAnalysis.Scoped

/-!
# Intrinsic class positions, chart isomorphisms and exact reader selection

Search terms · Laver rank quotient | local staircase | compiled path order |
annotated roster | grade names | exact rank selection | recursive reader

The class argument allows any good carrier with a local staircase. The
path comparison specializes to the compiled seed. Numerical names for
reader selection and annotated chart names have separate domains.
-/
set_option autoImplicit false
noncomputable section
namespace OrdinalAnalysisAdapters.NativeSelection
open OrdinalAnalysis OrdinalAnalysis.Scoped OrdinalAnalysis.Capability
open NativeConcreteOrdinal NativeLazyReceipt NativeLazyReceipt.Semantic
open NativeFiniteActorLD NativeOrderAssembly NativeLongAsk.HistoricalQuietGraph
open OrdinalAnalysisAdapters.LaverConcrete

def key : Adapters.AdapterKey := ⟨"native benchmark", "class order and rank names", none⟩

section
variable {M : NativeLazyReceipt.Semantic.Carrier} (G : Good M) (P : LocalStair G)
abbrev ClassSite (A : Type) := Scope (Order A) Type Unmeasured
def classes : ClassSite (RankClass G P) :=
  ⟨.benchmark, Laver.intrinsicOrder G P, RankClass G P, .unmeasured, .host, none⟩
abbrev ClassLaw (C : ClassSite (RankClass G P) → Prop) :=
  At (classes G P) key (Fixed (classes G P) C)
abbrev Irrefl {A : Type} (s : ClassSite A) := Notation.OrderIrreflexive s.presentation
abbrev Trans {A : Type} (s : ClassSite A) := Notation.OrderTransitive s.presentation
abbrev Total {A : Type} (s : ClassSite A) := Notation.OrderComparable s.presentation
abbrev Founded {A : Type} (s : ClassSite A) := Notation.WellFoundedSpec s.presentation
instance irrefl : ClassLaw G P Irrefl := install _ _ _ (classIrrefl G P)
instance trans : ClassLaw G P Trans := install _ _ _ (classTrans G P)
instance total : ClassLaw G P Total := install _ _ _ (classComparable G P)
instance founded : ClassLaw G P Founded := install _ _ _ (Laver.intrinsicWF G P)

abbrev Arena (A B : Type) := Scope ((A → A → Prop) × (A → B) × (B → Ordinal.{0}))
  Type (Measurement A Ordinal.{0})
def plays : Arena (Paired M) (RankClass G P) :=
  Scope.measured .benchmark
    ((fun t s : Paired M => Step M t.val s.val), rankMk G P, classPosition G P)
    ⟨(· ≤ ·), gameOrdinalRank G, chartType G P⟩ .host none
abbrev GameLaw (C : Arena (Paired M) (RankClass G P) → Prop) :=
  At (plays G P) key (Fixed (plays G P) C)
variable {A B : Type}
abbrev Recursion (s : Arena A B) :=
  Calibration.RankRecursion s.presentation.1 s.measurement.le (· + 1) s.measurement.rank
abbrev Exact (s : Arena A B) := Calibration.ExactRankMap s.measurement.le
  s.measurement.rank s.presentation.2.2 s.presentation.2.1
abbrev UpperMap (s : Arena A B) := Calibration.PointwiseRankUpper s.measurement.le
  s.measurement.rank s.presentation.2.2 s.presentation.2.1
abbrev LowerMap (s : Arena A B) := Calibration.PointwiseRankLower s.measurement.le
  s.measurement.rank s.presentation.2.2 s.presentation.2.1
instance recLaw : GameLaw G P Recursion := install _ _ _ (rankRecursion G P)
instance exactLaw : GameLaw G P Exact := install _ _ _ (exactRankMap G P)
instance upperLaw : GameLaw G P UpperMap := install _ _ _ (rankUpper G P)
instance lowerLaw : GameLaw G P LowerMap := install _ _ _ (rankLower G P)

theorem belowChart (a : Paired M) :
    (plays G P).measurement.rank a < (plays G P).measurement.ceiling := by
  change gameOrdinalRank G a < chartType G P
  rw [gameRankIsPosition G P a]
  exact Ordinal.typein_lt_type _ _
end

section
variable {S : Type} (G : SourceGraph S) (q : S)
abbrev histories := totalOrder (sumLt (sumLt unitLt unitLt) (pathLt G q))
abbrev compiled := totalOrder (classLt (Compile.compute G q CompileCanary.seed).board.good
  (allCompiledStair G q))
abbrev Bridge (A B : Type) := Scope (Order A × Order B) Type Unmeasured
def orders :=
  Scope.mk .benchmark (histories G q, compiled G q) (histories G q).Carrier
    Unmeasured.unmeasured .host none
variable {A B : Type}
abbrev IsoLaw (s : Bridge A B) := Notation.OrderIsomorphism s.presentation.1 s.presentation.2
abbrev Code (s : Bridge A B) := Notation.OrderEmbedding s.presentation.1 s.presentation.2
abbrev Strict (s : Bridge A B) := Notation.StrictEmbedding s.presentation.1.lt s.presentation.2.lt
abbrev Cofinal (s : Bridge A B) := Notation.CofinalEmbedding s.presentation.1.lt s.presentation.2.lt
abbrev Existence (s : Bridge A B) := Notation.HostEmbeddingExists s.presentation.1.lt s.presentation.2.lt
abbrev Has (C : Bridge _ _ → Sort _) := At (orders G q) key (Fixed (orders G q) C)
instance iso : Has G q IsoLaw := install _ _ _ (chartHistoryIso G q)
instance codeLaw : Has G q Code := install _ _ _ (chartHistoryCodeEmbedding G q)
instance strict : Has G q Strict := install _ _ _ (chartHistoryEmbedding G q)
instance cofinal : Has G q Cofinal := install _ _ _ (chartHistoryCofinal G q)
instance hasMap : Has G q Existence :=
  install _ _ _ (Notation.hostExists_ofOrderIsomorphism (chartHistoryIso G q))

abbrev Mapping := Scope ((histories G q).Carrier → (compiled G q).Carrier) Type Unmeasured
def via : Mapping G q :=
  ⟨.benchmark, (chartHistoryEmbedding G q).embed, (histories G q).Carrier, .unmeasured, .host, none⟩
abbrev MapLaw (C : Mapping G q → Prop) := At (via G q) key (Fixed (via G q) C)
abbrev Injects (s : Mapping G q) := Notation.MapInjective s.presentation
abbrev Unbounded (s : Mapping G q) := Notation.MapCofinal (compiled G q).lt s.presentation
abbrev Preserves (s : Mapping G q) :=
  Notation.ComparisonPreserved (histories G q).lt (compiled G q).lt s.presentation
abbrev Reflects (s : Mapping G q) :=
  Notation.ComparisonReflected (histories G q).lt (compiled G q).lt s.presentation
instance injects : MapLaw G q (Injects G q) := install _ _ _ (chartHistoryInjective G q)
instance unbounded : MapLaw G q (Unbounded G q) := install _ _ _ (chartHistoryMapCofinal G q)
instance preserves : MapLaw G q (Preserves G q) := install _ _ _ (chartHistoryPreserved G q)
instance reflects : MapLaw G q (Reflects G q) := install _ _ _ (chartHistoryReflected G q)

theorem sameMap : (Scoped.read (orders G q) key IsoLaw).forward.embed = (via G q).presentation := rfl
end

open NativeQuery.NativeAnnotatedChartOrder
def roster (g : Nat) : ClassSite Nat :=
  ⟨.benchmark, (AnnotatedChart.chartNotation g).order, Name g, .unmeasured, .host, none⟩
instance rosterWO (g : Nat) : At (roster g) key (Fixed (roster g) Founded) :=
  install _ _ _ (AnnotatedChart.providesWO g).witness.wf

def row (g : Nat) (q : State) (h : GradeRoot (g+2) q) :=
  Scope.mk .benchmark (compiled source q, totalOrder (sliceLt g (Classical.choose (intrinsicChartBlock g q h))))
    (compiled source q).Carrier Unmeasured.unmeasured .host none
instance rowIso (g : Nat) (q : State) (h : GradeRoot (g+2) q) :
    At (row g q h) key (Fixed (row g q h) IsoLaw) :=
  install _ _ _ (orderIso (Classical.choice (Classical.choose_spec (intrinsicChartBlock g q h))))

abbrev Position (A : Type) := Scope (A → A → Prop) Type (Measurement A Ordinal.{0})
abbrev Cut {A : Type} (s : Position A) := Calibration.CutExhaustion (· < ·) (· = ·)
  s.measurement.rank s.measurement.ceiling
def names (g : Nat) : Position (Name g) :=
  Scope.measured .benchmark (nameLt g) ⟨(· ≤ ·), Ordinal.typein (nameLt g), gradeNorm (g+2)⟩ .host none
instance namesCut (g : Nat) : At (names g) key (Fixed (names g) Cut) :=
  install _ _ _ (AnnotatedChart.providesCut g).witness

/- Every name denotes a position. The recursive machine acts on names,
not arbitrary ordinal inputs. The host output rank uses the unique quiet
state of an admitted program. -/
open NativeQuery.RecursiveCertificateSearch
def fixedNames (g : Nat) : Position Nat :=
  let r := (NativeQuery.GradeRankSelector.nameOrder g).lt
  Scope.measured .benchmark r ⟨(· ≤ ·), Ordinal.typein r, gradeNorm (g+2)⟩ .host none
def masterNames : Position Nat :=
  let r := NativeQuery.LocalMasterSelector.nameOrder.lt
  Scope.measured .benchmark r
    ⟨(· ≤ ·), Ordinal.typein r, NativeQuery.LocalMasterSelector.unionCeiling⟩ .host none
instance fixedCut (g : Nat) : At (fixedNames g) key (Fixed (fixedNames g) Cut) :=
  install _ _ _ (FixedRankSelector.providesCut g).witness
instance unionCut : At masterNames key (Fixed masterNames Cut) :=
  install _ _ _ GlobalRankSelector.providesCut.witness

abbrev Programs (A : Type) :=
  Scope (Position Nat × CodeEncoding A) Type (Measurement A Ordinal.{0})
abbrev Select {A : Type} (s : Programs A) := Calibration.ExactRankSelector
  (RealizationBackend.recursive machine nameCodec s.presentation.2)
  s.presentation.1.measurement.rank s.measurement.rank (· = ·)
def fixedPrograms (g : Nat) : Programs (FixedRankSelector.Program g) :=
  ⟨.benchmark, (fixedNames g, FixedRankSelector.programCodec g), Nat,
    ⟨(· ≤ ·), FixedRankSelector.rank g, gradeNorm (g+2)⟩, .machine machine, none⟩
def masterPrograms : Programs GlobalRankSelector.Program :=
  ⟨.benchmark, (masterNames, GlobalRankSelector.programCodec), Nat,
    ⟨(· ≤ ·), GlobalRankSelector.rank, NativeQuery.LocalMasterSelector.unionCeiling⟩,
    .machine machine, none⟩
instance fixedSelect (g : Nat) : At (fixedPrograms g) key (Fixed (fixedPrograms g) Select) :=
  install _ _ _ (FixedRankSelector.providesRecursiveSelector g).witness
instance unionSelect : At masterPrograms key (Fixed masterPrograms Select) :=
  install _ _ _ GlobalRankSelector.providesRecursiveSelector.witness

theorem fixedReadback (g a : Nat) :
    ((Scoped.read (fixedPrograms g) key Select).select a).val =
      NativeQuery.GradeRankSelector.selectTerm g a := rfl
theorem unionReadback (a : Nat) :
    ((Scoped.read masterPrograms key Select).select a).val =
      NativeQuery.LocalMasterSelector.selectTerm a := rfl

end OrdinalAnalysisAdapters.NativeSelection
