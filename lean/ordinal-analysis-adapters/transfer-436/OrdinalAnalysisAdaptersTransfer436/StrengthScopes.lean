import OrdinalAnalysis.Scoped
import OrdinalAnalysisAdaptersTransfer436.NotationStages
import OrdinalAnalysisAdaptersTransfer436.StockWellOrders
import OrdinalAnalysisAdaptersTransfer436.HilbertWitnesses
import OrdinalAnalysisAdaptersPA436.ProofTheory
import OrdinalAnalysisAdaptersBuchholzProof436.ProofTheory
import ControlledReflectionCapabilities

/-!
# Selecting finite stages, growth bounds and individual independence statements

Search terms · compatible upper bounds | finite support | limit union |
finite conjunction | witness extraction | controlled clock independence

Notation stages bound specified markers. Stock stages preserve the exact
checker result for a finite prefix, including failures. Both use host
functions. The comparison of finite conjunctions uses standard truth.
The independence laws each concern one sentence of the specified theory.
-/
set_option autoImplicit false
namespace OrdinalAnalysisAdapters.StrengthSelection
open OrdinalAnalysis Scoped Capability.Strength
open Z3Source StockStages

namespace Markers
open NotationStages
def key : Adapters.AdapterKey := ⟨"Notation","Increasing marker bounds",none⟩
abbrev Site := Scope System Type Unmeasured
def site (s : System) : Site := ⟨.benchmark, s, Nat, .unmeasured, .host, none⟩
abbrev ExistsAt (x : Site) :=
  StageFeasibility (Candidate := fun _ => OrdinalExpr x.presentation.presentation)
    x.presentation.dominates
abbrev Compatible (x : Site) :=
  StageCoherence (Candidate := fun _ => OrdinalExpr x.presentation.presentation)
    x.presentation.dominates (fun _ => x.presentation.presentation.order.lt)
instance feasible (s : System) : At (site s) key (Fixed (site s) ExistsAt) :=
  install _ _ _ s.feasible
instance coherent (s : System) : At (site s) key (Fixed (site s) Compatible) :=
  install _ _ _ s.coherent
end Markers

/-- The sequent calculus with exactly the union check on arbitrary sequents. -/
def omegaStock : JudgmentPresentation where
  name := "Stock finite-sort union"
  Formula := Fm
  Judgment := Seq
  closed := fun f => ⟨[],[f]⟩
  derives := provable none

namespace SupportBounds
open Z3Source.Support
def key : Adapters.AdapterKey := ⟨"Stock union","Finite sort support",none⟩
abbrev Prefix := Scope (Pf → Option Seq) Type Unmeasured
def streams : Prefix :=
  ⟨.component omegaStock, inferOmega, Nat → Pf, .unmeasured, .host, none⟩
abbrev fits (x : Prefix) (p : Nat → Pf) (n g : Nat) :=
  ∀ i, i ≤ n → infer (Ctx.empty (g + 2)) (p i) = x.presentation (p i)
abbrev ExistsAt (x : Prefix) := ∀ p,
  StageFeasibility (Candidate := fun _ => Nat) (fits x p)
abbrev Compatible (x : Prefix) := ∀ p,
  StageCoherence (Candidate := fun _ => Nat) (fits x p)
    (fun n g h => h = max g (level (p (n+1)) - 2))
instance feasible : At streams key (Fixed streams ExistsAt) :=
  install _ _ _ feasibleGrades
instance coherent : At streams key (Fixed streams Compatible) :=
  install _ _ _ coherentGrades
abbrev Progression := Scope (Option Nat → Seq → Prop) (Option Nat → Prop) Unmeasured
def theories : Progression := ⟨.theory omegaStock, provable, (· = none), .unmeasured, .host, none⟩
abbrev Union (x : Progression) := LimitTheoryUnion earlier x.admitted x.presentation
instance unionLaw : At theories key (Fixed theories Union) :=
  install _ _ _ unionExact
end SupportBounds

namespace Conjunctions
open Aperture.Bridge
open OrdinalAnalysisAdaptersACA0436.SuccessorWF (order truth)
def key : Adapters.AdapterKey := ⟨"Standard truth","Nonempty WO blocks",none⟩
abbrev Inputs := PR 2 × List (PR 2)
abbrev Site := Scope (Inputs → Prop) Type Unmeasured
def second : Site :=
  ⟨.benchmark, fun t => truth (l2Block t.1 t.2), Inputs, .unmeasured, .host, none⟩
def finite (g : Nat) : Site :=
  ⟨.component (.ofCalculus (Stock.stock (g+2))),
   fun t => standard (block (k:=g+2) (Nat.le_add_left _ _) t.1 t.2),
   Inputs, .unmeasured, .host, none⟩
abbrev Reduction (s : Site) := FiniteWFReduction s.presentation
  (fun t => (t.2 ++ [t.1]).map (fun p => (order p).before))
instance l2Equivalence : At second key (Fixed second Reduction) :=
  install _ _ _ finiteOrdersL2
instance stockEquivalence (g : Nat) : At (finite g) key (Fixed (finite g) Reduction) :=
  install _ _ _ (finiteOrders (k:=g+2) (Nat.le_add_left _ _))
end Conjunctions

namespace Growth
open PALogic.Spec.PA (Form)
def key : Adapters.AdapterKey := ⟨"Arithmetic","Numerical witness growth",none⟩
abbrev Site (P : Type) := Scope ((Form → Nat → Nat → Prop) × (P → Nat → Nat → Prop))
  (Form → Prop) Unmeasured
abbrev Bound {P : Type} (s : Site P) :=
  Capability.Strength.WitnessBound s.admitted s.presentation.1 s.presentation.2
open OrdinalAnalysisAdaptersPA436 in
def pa : Site BeeperPA.Ordinal.E0 :=
  ⟨.component Certificates.presentation, (witnessMeaning, growthBound),
   piTwoAdmission, .unmeasured, .host, none⟩
open OrdinalAnalysisAdaptersBuchholzProof436 in
def bi : Site (Nat × Nat) :=
  ⟨.component ArithmeticWitnesses.BarInduction.presentation, (witnessMeaning, growthBound),
   piTwoAdmission, .unmeasured, .host, none⟩
instance paBound : At pa key (Fixed pa Bound) :=
  install _ _ _ OrdinalAnalysisAdaptersPA436.paWitnessBound
instance biBound : At bi key (Fixed bi Bound) :=
  install _ _ _ OrdinalAnalysisAdaptersBuchholzProof436.pi11CABI_witnessBound
end Growth

namespace Threshold
open ControlledReflection GradedClockReflection.Matrix
def key : Adapters.AdapterKey := ⟨"Stock","Controlled sentence",none⟩
abbrev Site := Scope (Fm → Prop) Fm Unmeasured
def finite (g : Nat) : Site :=
  ⟨.theory (stockPresentation (g+2)), fun f => provable (some g) ⟨[],[f]⟩,
   controlledFormula g, .unmeasured, .host, none⟩
def limit : Site :=
  ⟨.theory omegaStock, fun f => provable none ⟨[],[f]⟩,
   GradedClockReflection.StockUpper.sentence unionMatrix, .unmeasured, .host, none⟩
abbrev Independent (s : Site) :=
  Capability.Strength.IndependenceSpec s.presentation Fm.neg
    (Aperture.Model.holds Aperture.Model.initial) s.admitted
instance grade (g : Nat) : At (finite g) key (Fixed (finite g) Independent) :=
  install _ _ _ (gradeIndependence g)
instance unionLaw : At limit key (Fixed limit Independent) :=
  install _ _ _ unionIndependence
end Threshold

end OrdinalAnalysisAdapters.StrengthSelection
