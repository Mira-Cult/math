import OrdinalAnalysisAdaptersTransfer436.PAHeights
import OrdinalAnalysisAdaptersTransfer436.CertifiedCuts
import OrdinalAnalysisAdaptersTransfer436.StockCeiling
import OrdinalAnalysisAdaptersTransfer436.HilbertScopes
import OrdinalAnalysisAdaptersTransfer436.ArithmeticTransfer
import OrdinalAnalysisAdaptersTransfer436.ExecutionScopes

/-!
# Source attainment and static certificate translations

Search terms · least uniform PA height | certified finite Buchholz cut |
Stock order type | cofinality | PRA discharge | compiler domain | inverse codec

The measurement uses the graph of attainment. Each ranked source has
exactly one ordinate. Stock ranks require the extra order laws even when
the proof checks. The separate static translations have no rank output.
-/
set_option autoImplicit false
noncomputable section
namespace OrdinalAnalysisAdapters.Attainment
open OrdinalAnalysis OrdinalAnalysis.Scoped OrdinalAnalysis.Operational
open OrdinalAnalysis.Positions ArithmeticWitnesses.Selection
open OrdinalAnalysisAdaptersAnalytical436 (atr pi11)
open Aperture.Levels (Present)

namespace Ranks
variable {S : Signature} {A I : Type}

abbrev Site (σ : Signature) (B J : Type) :=
  Scope (Target σ × CalibrationTarget (S := σ) B) (σ.Source → Prop) (Measurement J B)

/-- Retain the actual rank relation without choosing an ordinal for a
source outside its domain. -/
def measured (P : JudgmentPresentation) (T : Target S)
    (K : CalibrationTarget (S := S) A) (admitSource : S.Source → Prop) :
    Site S A {p : S.Source × A // K.attainedBy p.2 p.1} :=
  ⟨.component P, (T, K), admitSource,
    ⟨fun a b => a = b ∨ K.lt a b, fun p => p.val.2, K.ceiling⟩, .host, none⟩

abbrev Strict (s : Site S A I) :=
  Capability.Calibration.NoLargerAttainment s.presentation.1 s.presentation.2
abbrev Cofinal (s : Site S A I) :=
  Capability.Calibration.CofinalAttainment s.presentation.1 s.presentation.2

def key : Adapters.AdapterKey := ⟨"Source ranks", "graph of attainment", none⟩
abbrev Law (s : Site S A I) (C : Site S A I → Prop) := At s key (Fixed s C)

def heights := measured pa.native PAHeights.verifier PAHeights.calibration PAHeights.accepted
def cuts := measured (extension pi11).native CertifiedCuts.verifier
  CertifiedCuts.calibration CertifiedCuts.accepted

variable (g : Nat)
def orders := measured (.ofCalculus (Stock.stock (g+2))) StockReader.goal
  (StockCeiling.target (g+2)) (fun p => ∃ i : Present (g+2), StockCeiling.input i = p)

abbrev Exact (s : Site S A I) :=
  ∀ p, s.admitted p ↔ ∃! a, s.presentation.2.attainedBy a p

theorem heightsExact : Exact heights := PAHeights.exactDomain
theorem cutsExact : Exact cuts := CertifiedCuts.exact_domain
theorem ordersExact : Exact (orders g) := by
  intro p
  constructor
  · rintro ⟨i, rfl⟩
    exact StockCeiling.total i
  · rintro ⟨_, ⟨i, e, _⟩, _⟩
    exact ⟨i,e⟩

instance paStrict : Law heights Strict := install _ _ _ PAHeights.strict
instance cutStrict : Law cuts Strict := install _ _ _ CertifiedCuts.strict
instance cutCofinal : Law cuts Cofinal := install _ _ _ CertifiedCuts.cofinal
instance orderStrict : Law (orders g) Strict :=
  install _ _ _ (StockCeiling.strict (k := g+2) (by omega))
instance orderCofinal : Law (orders g) Cofinal := install _ _ _ StockCeiling.cofinal

/-- A successful check alone cannot be the domain of this rank. -/
theorem notAllChecked : ∃ p, (orders g).presentation.1.source p ∧ ¬ (orders g).admitted p := by
  obtain ⟨h,h'⟩ := StockCeiling.unranked (k := g+2) (by omega)
  exact ⟨_,h,fun hp => h' (((ordersExact g _).mp hp).exists)⟩

end Ranks

namespace Static
open OrdinalAnalysisAdapters.Execution (FrontEnd ParseSite Domain Sound)
open ArithmeticWitnesses.Encoding (System)
open OrdinalAnalysis.Subsystems (Route)

inductive Task where
  | discharge | arithmetic | toATR | toPi | readATR | readPi

namespace Task
def source : Task → JudgmentPresentation
  | .discharge => pra.native
  | .arithmetic => pa.native
  | .toATR | .toPi => comprehension.native
  | .readATR => (extension atr).native
  | .readPi => (extension pi11).native

def front {X : Type} {Y : X → Type} {D : X → Prop} {V : (x : X) → Y x → Prop}
    (c : CheckedCompiler X Y D V) : FrontEnd :=
  ⟨X, Y, D, V, c.compile⟩

def parser : Task → FrontEnd
  | .discharge => front OrdinalAnalysisAdaptersPRA436.Discharge.compiler
  | .arithmetic => front ArithmeticTransfer.compiler
  | .toATR => front Route.acaAtr.compiler
  | .toPi => front Route.acaPi.compiler
  | .readATR => front System.atr0.codec.decodeProof
  | .readPi => front System.pi11ca.codec.decodeProof

variable (t : Task)
def key : Adapters.AdapterKey := ⟨t.source.name, "static proof translation", none⟩
def site : ParseSite :=
  ⟨.component t.source, t.parser, ⟨t.parser.input,t.parser.accepted⟩, .unmeasured, .host, none⟩

instance exact : At t.site t.key (Fixed t.site Domain) := by
  apply install
  cases t
  · exact OrdinalAnalysisAdaptersPRA436.Discharge.domain
  · exact ArithmeticTransfer.domain
  · exact Route.acaAtr.domain
  · exact Route.acaPi.domain
  · exact System.atr0.domain
  · exact System.pi11ca.domain

instance sound : At t.site t.key (Fixed t.site Sound) := by
  apply install
  cases t
  · exact OrdinalAnalysisAdaptersPRA436.Discharge.output
  · exact ArithmeticTransfer.output
  · exact Route.acaAtr.output
  · exact Route.acaPi.output
  · exact System.atr0.output
  · exact System.pi11ca.output

end Task
end Static
end OrdinalAnalysisAdapters.Attainment
