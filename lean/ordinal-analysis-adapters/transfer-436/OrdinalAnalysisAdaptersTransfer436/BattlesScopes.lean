import OrdinalAnalysis.Scoped
import OrdinalAnalysisAdaptersBuchholzProof436.ProofTheory
import OrdinalAnalysisAdaptersTransfer436.BattleRank
import OrdinalAnalysisAdaptersTransfer436.HilbertWitnesses

/-!
# BI derivability, infinitary proof bounds and single-battle costs

Search terms · bar induction | positive completeness | tower height | collapse |
T0Rel | immediate replacements | hydraStep | maximal history

The Hilbert input is a derivability proposition. The embedding gives
existence of parameters for the infinitary proof. The collapse has a
different source, with positivity and a cut-free derivation required.
The two operational rank recursions have no specified supremum.
-/
set_option autoImplicit false
noncomputable section
namespace OrdinalAnalysisAdapters.Battles
open OrdinalAnalysis OrdinalAnalysis.Scoped OrdinalAnalysis.Capability
open OrdinalAnalysisAdaptersBuchholzProof436 OrdinalAnalysisAdaptersBuchholzProof436.Reduction
open ArithmeticWitnesses L2Logic BuchholzOrdinals BuchholzOrdinals.Ordinal
open scoped BuchholzOrdinals.TextbookBuchholz

abbrev key := textbookKey
abbrev Has {P : Type _} {F : Type _} {M : Type _} (s : Scope P F M)
    (C : Scope P F M → Sort _) := At s key (Fixed s C)

abbrev Input := Scope JudgmentPresentation (L2.Form → Prop) Unmeasured
def fragment : Input := ⟨.component BarInduction.presentation, BarInduction.presentation,
  truePositive L2.ofPA, .unmeasured, .host, none⟩
def hilbert : Input := ⟨.theory BarInduction.presentation, BarInduction.presentation,
  Pi11CABI.Derives, .unmeasured, .host, none⟩
abbrev Complete (s : Input) :=
  Derivation.ImplicitObjectCompleteness BarInduction.presentation s.admitted
abbrev Direct (s : Input) := ∀ p, s.admitted p →
  Derivation.LiteralObjectDerivation BarInduction.presentation p
abbrev Truth (_ : Input) :=
  Derivation.ImplicitObjectSoundness BarInduction.presentation L2.SentenceTrue

instance complete : Has fragment Complete := install _ _ _ BarInduction.positive
instance direct : Has fragment Direct := install _ _ _ (fun _ h => BarInduction.derivation h)
instance truth : Has hilbert Truth := install _ _ _ BarInduction.fullSound

abbrev Output (I J : Type) := Scope (I → J → Prop) (I → Prop) Unmeasured
abbrev ExistsProof {I J : Type} (s : Output I J) :=
  Derivation.ProofExistence I J s.admitted s.presentation

def tower : Output L2.Form TowerBound :=
  ⟨.theory BarInduction.presentation, embedResult, Pi11CABI.Derives, .unmeasured, .host, none⟩
def withoutCuts : Output L2.Form TowerBound :=
  { tower with presentation := cutFreeResult }
def positive : Output CollapseRequest OT :=
  ⟨.component BarInduction.presentation, collapseResult, collapseAdmitted, .unmeasured, .host, none⟩

instance embedding : Has tower ExistsProof := install _ _ _ embedProofExistence
instance cutFree : Has withoutCuts ExistsProof := install _ _ _ cutFreeProofExistence
instance collapsing : Has positive ExistsProof := install _ _ _ collapseProofExistence

theorem inhabited : (∃ p, fragment.admitted p ∧ hilbert.admitted p) ∧
    ∃ q, positive.admitted q := by
  have f : fragment.admitted (L2.ofPA (.eq .zero .zero)) :=
    ⟨.eq .zero .zero, rfl, trivial, rfl, rfl⟩
  refine ⟨⟨_, f, Scoped.read fragment key Direct _ f⟩,
    ⟨⟨0,cTower 0,2,[.lit true]⟩, le_rfl, .axLit (hasOmega_cTower 0) (by simp), ?_⟩⟩
  intro F hF
  obtain rfl := List.mem_singleton.mp hF
  trivial

abbrev OrderSite := Scope (OrdinalAnalysis.Order OT) (OT → Prop) Unmeasured
def terms : OrderSite := ⟨.benchmark, reductionOrder, reductionOrder.legal, .unmeasured, .host, none⟩
abbrev WF (s : OrderSite) := Notation.WellFoundedSpec s.presentation
abbrev Strict (s : OrderSite) := Notation.OrderIrreflexive s.presentation
instance wfTerms : Has terms WF := install _ _ _ reductionWellFounded
instance strictTerms : Has terms Strict := install _ _ _ irrefl

abbrev Children := Scope (Node → Nat → Node) (Node → Prop) Unmeasured
def replacements : Children := ⟨.benchmark, child, branching, .unmeasured, .host, none⟩
abbrev Below (s : Children) := Notation.FundamentalBelow reductionOrder s.admitted s.presentation
abbrev Cover (s : Children) := Notation.FundamentalCofinal reductionOrder s.admitted s.presentation
instance earlier : Has replacements Below := install _ _ _ below
instance covered : Has replacements Cover := install _ _ _ covers

abbrev Ranked (A : Type) := Scope (A → A → Prop) Type (A → Ordinal.{0})
def tree : Ranked OT := ⟨.benchmark, T0Rel, OT, treeRank, .host, none⟩
def battle : Ranked Battle := ⟨.benchmark, move, Battle, battleRank, .host, none⟩
abbrev Recursion {A : Type} (s : Ranked A) :=
  Calibration.RankRecursion s.presentation (· ≤ ·) Order.succ s.measurement
abbrev Bound (s : Ranked Battle) :=
  Calibration.PointwiseRankUpper (· ≤ ·) s.measurement tree.measurement Prod.fst

instance treeLaw : Has tree Recursion := install _ _ _ treeRecursion
instance battleLaw : Has battle Recursion := install _ _ _ battleRecursion
instance projection : Has battle Bound := install _ _ _ Reduction.upper

/-- The two recursions differ even on valid states. -/
theorem losesRank : ∃ s, valid s ∧ battle.measurement s < tree.measurement s.1 :=
  ⟨rounds.root 0, roots 0, firstStrict⟩

abbrev Costs := Scope (List Battle → Nat) (Nat → List Battle → Prop) (Nat → Nat)
def costs (u : Nat → Nat) : Costs :=
  ⟨.benchmark, List.length, fromLaunch u, duration u, .host, none⟩
abbrev Bounded (s : Costs) := Resource.HistoryCostUpper s.admitted s.presentation s.measurement
abbrev Attained (s : Costs) := Resource.HistoryCostAttained s.admitted s.presentation s.measurement
instance bounded (u : Nat → Nat) : Has (costs u) Bounded := install _ _ _ (historyUpper u)
instance attained (u : Nat → Nat) : Has (costs u) Attained := install _ _ _ (historyAttained u)

end OrdinalAnalysisAdapters.Battles
