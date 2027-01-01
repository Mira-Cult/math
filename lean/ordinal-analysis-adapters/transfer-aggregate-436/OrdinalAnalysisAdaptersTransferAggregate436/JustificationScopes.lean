import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyOriginalHistoryCapability
import ControlledReflectionCapabilities
import OrdinalAnalysisAdaptersCollapseArithmetic436.CanonicalPRA
import AggregateCapabilities
import OrdinalAnalysis.ScopedNumerical
import OrdinalAnalysisAdaptersTransfer436.RelativeOrders
import OrdinalAnalysisAdaptersTransfer436.InheritedWellOrders
import OrdinalAnalysisAdaptersTransfer436.StockWellOrders
import OrdinalAnalysisAdaptersTransfer436.HilbertWitnesses

/-!
# Scopes for relative well-foundedness and object certificates

Search terms · cofinal cuts | successor order | adjoin top | Stock WO |
Hilbert derivability | ACA₀ exponentiation | term equality

The relative host implications, object certificates and standard-model
meanings have separate contracts. Certificate selection may use choice.
No rank or theory norm is attached to any of these operations.
-/
set_option autoImplicit false

namespace OrdinalAnalysis.Justified
open Scoped Capability.Justification HilbertJustification Aperture.Bridge

namespace Cuts
open NotationStages
def key : Adapters.AdapterKey := ⟨"Notation","Strict initial cuts",none⟩
abbrev Site := Scope System Type Unmeasured
def site (s : System) : Site := ⟨.benchmark,s,Nat,.unmeasured,.host,none⟩
abbrev Relative (x : Site) :=
  RelativeWellFoundedness x.presentation.presentation.order
    (∀ n, WellFoundedSpec (x.presentation.presentation.order.cut (x.presentation.cut n)))
instance cuts (s : System) : At (site s) key (Fixed (site s) Relative) :=
  install _ _ _ s.relative
end Cuts

abbrev Site := Scope NamedBase Type Unmeasured
def key (b : NamedBase) : Adapters.AdapterKey := ⟨b.name,"Object laws",some b.name⟩
def laws (b : NamedBase) (family : Type) : Site :=
  ⟨.component (.ofCalculus (.ofNamedBase b)), b, family, .unmeasured, .host, some b⟩
abbrev Law (s : Site) (C : Site → Sort _) := At s (key s.presentation) (Fixed s C)

namespace Stock
open Z3Source Z3Source.Support OrdinalAnalysisAdapters.Stock OrdinalAnalysisAdapters.StockStages
open OrdinalAnalysisAdaptersACA0436.SuccessorWF (order)
open FiniteOrderAnalysis.HenkinOrderClosure FiniteOrderAnalysis.HenkinWordOrder
variable (g : Nat)
abbrev k := g + 2
theorem enough : 2 ≤ k g := Nat.le_add_left _ _

def family (F : Type) : Site :=
  ⟨.component (.ofCalculus (stock (k g))), base (k g), F, .unmeasured, .host, some (base (k g))⟩
def diagrams := family g (Diagram.Henkin (k g))
def pairs := family g (Sentence (k g) × Sentence (k g))
def schema := family g (InstanceAt (k g))
def orders := family g (PR 2)
def words := family g (Subtype (· = wordOrderCode))

abbrev Checked (_ : Site) :=
  ∀ M, ObjectCheckerSound (base (k g)) ((semantics (k g)).formula M)
abbrev Arrow (_ : Site) :=
  ∀ M, ImplicationSemantics (base (k g)) ((semantics (k g)).formula M)
abbrev Conj (_ : Site) := ∀ (M : Diagram.Henkin (k g)) (a b : Sentence (k g)),
  FormulaMeaning ((semantics (k g)).formula M) (conjunction (k g) a b)
    (M.truth a.val ∧ M.truth b.val)
abbrev Project (_ : Site) :=
  ∀ a b, BaseImplication (base (k g)) (conjunction (k g) a b) a
abbrev Comprehension (_ : Site) :=
  ∀ i, BaseProof (base (k g)) (comprehension (k g) i)
abbrev Explicit (_ : Site) := ∀ p,
  ObjectRelativeWF (base (k g)) (order (successorOrder p)) (WellFoundedSpec (order p))
    standard (woSentence (enough g) p) (woSentence (enough g) (successorOrder p))
abbrev Implicit (_ : Site) := ∀ p,
  ImplicitRelativeWF (.ofCalculus (stock (k g))) (order (successorOrder p))
    (WellFoundedSpec (order p)) standard
    ((base (k g)).implies (woSentence (enough g) p) (woSentence (enough g) (successorOrder p)))
abbrev Host (_ : Site) := ∀ p,
  RelativeWellFoundedness (order (successorOrder p)) (WellFoundedSpec (order p))
abbrev Word (_ : Site) :=
  ObjectWF (base (k g)) (order wordOrderCode) standard (woSentence (enough g) wordOrderCode)

instance checked : Law (diagrams g) (Checked g) := install _ _ _ (checkerSound _)
instance arrow : Law (diagrams g) (Arrow g) := install _ _ _ (implicationTruth _)
instance conj : Law (pairs g) (Conj g) := install _ _ _ (conjunctionTruth _)
instance project : Law (pairs g) (Project g) := install _ _ _ (projectLeft _)
instance comp : Law (schema g) (Comprehension g) := install _ _ _ (comprehensionProof _)
noncomputable instance explicit : Law (orders g) (Explicit g) := install _ _ _ (successorWO (enough g))
instance implicitWO : Law (orders g) (Implicit g) := install _ _ _ (implicitSuccessorWO (enough g))
instance host : Law (orders g) Host := install _ _ _ (hostSuccessorWO _ (enough g))
noncomputable instance word : Law (words g) (Word g) := install _ _ _ (wordWO (enough g))
end Stock

/-- Retain the independently presented Hilbert derivability relation
alongside the particular certificate checker used for object WF. -/
def acaFamily (family : Type) : Site :=
  { laws OrdinalAnalysisAdaptersACA0436.SuccessorWF.base family with
    subject := .component OrdinalAnalysisAdaptersACA0436.Certificates.presentation }
def strongFamily (T : OrdinalAnalysisAdaptersAnalytical436.Spec) (family : Type) : Site :=
  { laws (analyticalBase T) family with
    subject := .component (OrdinalAnalysisAdaptersAnalytical436.presentation T) }

namespace Second
open OrdinalAnalysisAdaptersACA0436.SuccessorWF OrdinalAnalysisAdaptersAnalytical436
open L2Logic.ACA0.PRWellFoundedness Aperture.Code
variable (T : Spec)
def orders := acaFamily (PR 2)
def extended := strongFamily T (PR 2)
abbrev Explicit (_ : Site) := ∀ p,
  ObjectRelativeWF base (order (adjoinTop p)) (WellFoundedSpec (order p))
    truth (wfF p) (wfF (adjoinTop p))
abbrev Implicit (_ : Site) := ∀ p,
  ImplicitRelativeWF OrdinalAnalysisAdaptersACA0436.Certificates.presentation
    (order (adjoinTop p)) (WellFoundedSpec (order p)) truth (.imp (wfF p) (wfF (adjoinTop p)))
abbrev Host (_ : Site) := ∀ p,
  RelativeWellFoundedness (order (adjoinTop p)) (WellFoundedSpec (order p))
abbrev Strong (_ : Site) := ∀ p,
  ObjectRelativeWF (analyticalBase T) (order (adjoinTop p)) (WellFoundedSpec (order p))
    truth (wfF p) (wfF (adjoinTop p))
abbrev Derived (_ : Site) := ∀ p,
  ImplicitRelativeWF (presentation T) (order (adjoinTop p)) (WellFoundedSpec (order p))
    truth (.imp (wfF p) (wfF (adjoinTop p)))
abbrev Meaning (_ : Site) := ∀ p,
  FormulaMeaning truth (.imp (wfF p) (wfF (adjoinTop p)))
    (WellFoundedSpec (order p) → WellFoundedSpec (order (adjoinTop p)))

noncomputable instance explicit : Law orders Explicit := install _ _ _ relative
instance implicitWF : Law orders Implicit := install _ _ _ implicitRelative
instance host : Law orders Host := install _ _ _ hostRelative
noncomputable instance strong : Law (extended T) (Strong T) := install _ _ _ (successor T)
instance derived : Law (extended T) (Derived T) := install _ _ _ (successorImplicit T)
instance meaning : Law (extended T) Meaning := install _ _ _ successorMeaning
end Second

namespace Width
open OrdinalAnalysisAdaptersArrowFloorACA436 OrdinalAnalysisAdaptersAnalytical436
open L2Logic.ACA0.PRWellFoundedness Aperture.Graded.ArrowFloor
variable (T : Spec)
def widths := acaFamily Nat
def extended := strongFamily T Nat
abbrev Meaning (_ : Site) := ∀ d,
  FormulaMeaning truth (wfF (program d)) (WellFoundedSpec (historyOrder d))
abbrev FixedWidth (_ : Site) := ∀ d, ObjectWF base (historyOrder d) truth (wfF (program d))
abbrev Strong (_ : Site) := ∀ d, ObjectWF (analyticalBase T) (historyOrder d) truth (wfF (program d))
instance meaning : Law widths Meaning := install _ _ _ fixedWidthMeaning
noncomputable instance widthsWF : Law widths FixedWidth := install _ _ _ fixedWidthObjectWF
noncomputable instance strong : Law (extended T) (Strong T) :=
  install _ _ _ (InheritedWellOrders.fixedWidth T)
end Width

namespace Exponent
open OrdinalAnalysisAdaptersACA0WOP436 OrdinalAnalysisAdaptersAnalytical436
open OrdinalAnalysisAdaptersACA0436.SuccessorWF (base)
open L2Logic.OmegaExponent
variable (T : Spec)
def inputs := acaFamily Input
def extended := strongFamily T Input
abbrev Preserve (_ : Site) :=
  ObjectOperatorPreservation base OrderFunctor.exponentWords inputOrder (fun _ => True)
    truth preservationFormula
abbrev Strong (_ : Site) :=
  ObjectOperatorPreservation (analyticalBase T) OrderFunctor.exponentWords inputOrder
    (fun _ => True) truth preservationFormula
noncomputable instance preserve : Law inputs Preserve := install _ _ _ preservationDictionary
noncomputable instance strong : Law (extended T) (Strong T) :=
  install _ _ _ (InheritedWellOrders.exponent T)
end Exponent

namespace Equality
open PALogic.Spec.PA Aperture.PRA Aperture.PRA.Object
def first := laws paBase (Term × Term)
def primitive := laws praBase (Tm × Tm)
abbrev First (_ : Site) := ∀ ν (t u : Term),
  FormulaMeaning (OrdinalAnalysisAdaptersPA436.Certificates.semantics.formula ν)
    (.eq t u) (t.eval ν = u.eval ν)
abbrev Primitive (_ : Site) := ∀ (M : Type) [Ops M] (ν : Nat → M) (t u : Tm),
  FormulaMeaning ((OrdinalAnalysisAdaptersPRA436.Certificates.semantics M).formula ν)
    (.eq t u) (t.val ν = u.val ν)
instance pa : Law first First := install _ _ _ paEquality
instance pra : Law primitive Primitive := install _ _ _ praEquality

open ArithmeticWitnesses.BarInduction
def bar : Scope JudgmentPresentation Type Unmeasured :=
  ⟨.component presentation,presentation,Term × Term,.unmeasured,.host,none⟩
def barKey : Adapters.AdapterKey := ⟨presentation.name,"Universal equality",none⟩
abbrev Universal (_ : Scope JudgmentPresentation Type Unmeasured) := ∀ (t u : Term),
  FormulaMeaning L2Logic.L2.SentenceTrue (.eq t u) (∀ ν, t.eval ν = u.eval ν)
instance bi : At bar barKey (Fixed bar Universal) := install _ _ _ universalEquality
end Equality

namespace History
open ParameterFreeReaders ParameterFreeReaders.Buchholz.ID.Candidates
open ParameterFreeReaders.ObjectID.Named
def allTerms := laws pi11Base (PR 3 × Term)
def closedTerms := laws pi11Base (PR 3 × {t : Term // ∃ A, Typed [] t A})
abbrev Meaning (_ : Site) := ∀ p t,
  FormulaMeaning fullTruth (originalHistoryWOFormula p t)
    (WellFoundedSpec (originalHistoryOrder p t))
abbrev Certified (_ : Site) := ∀ p {t : Term} {A : Ty}, Typed [] t A →
  ObjectWF pi11Base (originalHistoryOrder p t) fullTruth (originalHistoryWOFormula p t)
instance meaning : Law allTerms Meaning := install _ _ _ originalHistoryMeaning
noncomputable instance proof : Law closedTerms Certified :=
  install _ _ _ originalTypedHistoryObjectWF
end History

namespace Prefix
open NativeLongAsk NativeLongAsk.OrderSemantic NativeLongAsk.OrderSemantic.AggregateCalibration
open NativeLongAsk.HistoricalQuietGraph Aperture Aperture.Levels
variable (g : Nat)
def prefixes := laws (stockNamedBase (g + 2)) Nat
noncomputable abbrev cut (n : Nat) :=
  (Aggregate.order (semanticAlgebra g) OrderFormation.root potentialOrder).cut
    (Aggregate.cutoff (semanticAlgebra g) OrderFormation.root potentialOrder n)
abbrev Meaning (_ : Site) := ∀ n,
  FormulaMeaning (Aperture.Model.holds Aperture.Model.initial)
    (WO (Aperture.Formula.formula (prefixCutPR g n))) (WellFoundedSpec (cut g n))
abbrev Certified (_ : Site) := ∀ n,
  ObjectWF (stockNamedBase (g + 2)) (cut g n) (Aperture.Model.holds Aperture.Model.initial)
    (WO (Aperture.Formula.formula (prefixCutPR g n)))
instance meaning : Law (prefixes g) (Meaning g) := install _ _ _ (prefixCutMeaning g)
noncomputable instance proof : Law (prefixes g) (Certified g) := install _ _ _ (prefixObjectWF g)
end Prefix

/- The original PRA statements have Prop-valued derivability in two
different judgment presentations. Neither asserts a certificate generator. -/
namespace Literal
open OrdinalAnalysisAdapters.ControlledReflection
open GradedClockReflection.StockUpper
abbrev Raw := Scope JudgmentPresentation Type Unmeasured
def site (P : JudgmentPresentation) (family : Type) : Raw :=
  ⟨.component P,P,family,.unmeasured,.host,none⟩
def label (s : Raw) : Adapters.AdapterKey := ⟨s.presentation.name,"Literal sentences",none⟩
abbrev Claim (s : Raw) (C : Raw → Sort _) := At s (label s) (Fixed s C)
def matrices (g : Nat) := site (stockPresentation (g + 2)) (PR 2)
abbrev Meaning (_ : Raw) := ∀ p,
  FormulaMeaning (Aperture.Model.holds Aperture.Model.initial)
    (sentence p) (∀ b, ∃ n, test p n b = 1)
instance meaning (g : Nat) : Claim (matrices g) Meaning := install _ _ _ numericalPi2Meaning

def grades := site NativePRA.presentation Nat
abbrev Clock (_ : Raw) := ∀ g, LiteralArithmeticDescent NativePRA.presentation
  (NativePRA.formula g) NativePRA.truth (NativePRA.accepted g) (NativePRA.mark g) (NativePRA.before g)
instance clock : Claim grades Clock := install _ _ _ NativePRA.arithmeticDescent

open OrdinalAnalysisAdaptersCollapseArithmetic436.CanonicalPRA
def programs := site OrdinalAnalysisAdaptersPRA436.presentation (PR 1)
abbrev Collapse (_ : Raw) := ∀ k, LiteralArithmeticDescent OrdinalAnalysisAdaptersPRA436.presentation
  (strictFormula k) truth (accept k) (mark k) before
instance collapse : Claim programs Collapse := install _ _ _ arithmeticDescent
end Literal

end OrdinalAnalysis.Justified
