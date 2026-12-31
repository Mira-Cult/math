import OrdinalAnalysis
import OrdinalAnalysisAdapters436
import OrdinalAnalysisAdaptersGuarded436
import OrdinalAnalysisAdaptersEditor436
import OrdinalAnalysisAdaptersAccounting436
import OrdinalAnalysisAdaptersPaidScripts436

set_option autoImplicit false
namespace OrdinalAnalysisAdaptersGranular436
open OrdinalAnalysis

namespace Clock
open OrdinalAnalysisAdapters.GradedClocks

theorem legal : Capability.Notation.LegalCheckExact literalHistories literalHistoryDecisions.legalCheck :=
  Capability.Notation.legalCheck_ofDecisionOps literalHistoryDecisions

theorem compare : Capability.Notation.ComparisonCheckExact literalHistories literalHistoryDecisions.lessCheck :=
  Capability.Notation.compareCheck_ofDecisionOps literalHistoryDecisions

theorem allTrans : Capability.Notation.OrderTransitive literalAll := Capability.Notation.trans_ofLinearSpec literalAll_linear
theorem allComparable : Capability.Notation.OrderComparable literalAll := Capability.Notation.comparable_ofLinearSpec literalAll_linear

theorem historyTrans : Capability.Notation.OrderTransitive literalHistories :=
  fun a b c _ _ _ h k => allTrans a b c trivial trivial trivial h k

theorem historyComparable : Capability.Notation.OrderComparable literalHistories :=
  fun a b _ _ => allComparable a b trivial trivial
theorem allIrreflexive : Capability.Notation.OrderIrreflexive literalAll := Capability.Notation.irrefl_ofWellFounded literalAll_wf
theorem historyIrreflexive : Capability.Notation.OrderIrreflexive literalHistories := Capability.Notation.irrefl_ofWellFounded literalHistories_wf

noncomputable def typedLegal := Capability.Realization.typedLegal_ofTypedNumericalOrder literalTypedPR
noncomputable def typedCompare := Capability.Realization.typedCompare_ofTypedNumericalOrder literalTypedPR

/-- Actual numeric presentation of the entire rootless order: the
published literal PR comparison, with exact correspondence to the
existing mathematical comparison. This presentation is computational
data, unlike the noncomputable definition of literalAll. -/
def rootlessNumericOrder : Order Nat :=
  ⟨fun _ => True, fun a b => Aperture.Bridge.test Aperture.Graded.Wide.literal a b = 1⟩

theorem rootlessNumericExact (a b : Nat) :
    rootlessNumericOrder.before a b ↔ literalAll.before a b := by
  change Aperture.Bridge.test Aperture.Graded.Wide.literal a b = 1 ↔ literalAll.before a b
  exact beq_iff_eq.symm.trans (literalAllDecisions.lessExact a b trivial trivial)

def rootlessProfile :
    Adapters.Profile ⟨"finite-order arithmetic","literal rootless numeric order",none⟩ (Order Nat) :=
  ⟨rootlessNumericOrder⟩

def rootlessDictionary : DecisionOps rootlessProfile.target where
  legalCheck _ := true
  lessCheck a b := Aperture.Bridge.test Aperture.Graded.Wide.literal a b == 1
  legalExact _ := by simp [rootlessProfile,rootlessNumericOrder]
  lessExact _ _ _ _ := beq_iff_eq

section
local instance rootlessProvides : Adapters.Provides rootlessProfile DecisionOps :=
  Adapters.provide rootlessProfile DecisionOps rootlessDictionary

theorem compare_dictionary (a b : Nat) :
    Adapters.compare rootlessProfile a b = Adapters.compareExplicit rootlessDictionary a b :=
  rfl

theorem compare_dictionary_exact (a b : Nat) :
    Adapters.compare rootlessProfile a b = true ↔ literalAll.before a b :=
  (Adapters.compare_correct rootlessProfile a b trivial trivial).trans (rootlessNumericExact a b)

#eval Adapters.compareExplicit rootlessDictionary 0 1
#eval Adapters.compare rootlessProfile 0 1
end

end Clock

namespace Source
open OrdinalAnalysisAdapters436.ArithmeticSource
def finiteCalculus (n : Nat) := Calculus.ofPresentation "finite order Stock source" (finitePresentation n)
def unionCalculus := Calculus.ofPresentation "finite-proof union Stock source" omegaPresentation

theorem finiteCheckerSound (n : Nat) : Capability.Derivation.CheckerAccepts (finiteCalculus n) :=
  (Capability.Derivation.ofPresentation_exact _ (finitePresentation n)).sound

theorem finiteCheckerComplete (n : Nat) : Capability.Derivation.CheckerRecognizes (finiteCalculus n) :=
  (Capability.Derivation.ofPresentation_exact _ (finitePresentation n)).complete

theorem unionCheckerSound : Capability.Derivation.CheckerAccepts unionCalculus :=
  (Capability.Derivation.ofPresentation_exact _ omegaPresentation).sound

theorem unionCheckerComplete : Capability.Derivation.CheckerRecognizes unionCalculus :=
  (Capability.Derivation.ofPresentation_exact _ omegaPresentation).complete

end Source

namespace Guarded
open OrdinalAnalysisAdapters436.Guarded

theorem stockDomain :
    Capability.Reduction.CompilerExactDomain (fun i : Z3Source.Ctx × Z3Source.Pf =>
      1 < i.1.length ∧ (Z3Source.infer i.1 i.2).isSome = true) stockCompiler.compile :=
  Capability.Reduction.domain_ofCheckedCompiler stockCompiler

theorem stockOutput :
    Capability.Reduction.CompilerOutputSound (fun (i : Z3Source.Ctx × Z3Source.Pf) t =>
      RichGentzen.pairCheck i.1 i.2 t = true) stockCompiler.compile :=
  Capability.Reduction.sound_ofCheckedCompiler stockCompiler

/-- The existing checked data-producing guarded normalization compiler. -/
def compilerTarget : Adapters.CompilationTarget (Z3Source.Ctx × Z3Source.Pf)
    (fun _ => RichGentzen.Tree) :=
  ⟨fun i => 1 < i.1.length ∧ (Z3Source.infer i.1 i.2).isSome = true,
    fun i t => RichGentzen.pairCheck i.1 i.2 t = true⟩

def compilerProfile :
    Adapters.Profile ⟨"finite-order arithmetic","guarded signed cut-free compiler",none⟩
      (Adapters.CompilationTarget (Z3Source.Ctx × Z3Source.Pf) (fun _ => RichGentzen.Tree)) :=
  ⟨compilerTarget⟩

def compilerDictionary : Adapters.CompilerDictionary compilerProfile.target :=
  stockCompiler

section
local instance compilerProvides : Adapters.Provides compilerProfile Adapters.CompilerDictionary :=
  Adapters.provide compilerProfile Adapters.CompilerDictionary compilerDictionary

theorem compile_dictionary (i : Z3Source.Ctx × Z3Source.Pf) :
    Adapters.compile compilerProfile i = Adapters.compileExplicit compilerDictionary i :=
  rfl

-- Normalize an actual admitted source proof of 0 = 0 at finite ceiling 2.
#eval (Adapters.compileExplicit compilerDictionary
  (Z3Source.Ctx.empty 2, Z3Source.Pf.eqRefl .nat (.num .zero))).isSome
#eval (Adapters.compile compilerProfile
  (Z3Source.Ctx.empty 2, Z3Source.Pf.eqRefl .nat (.num .zero))).isSome
end

end Guarded

namespace Editor
open OrdinalAnalysisAdaptersEditor436
open Z3Source
open StockTheoryLeafEnvelope (Root)
open StockIndexedSourceScopedRoute (lookupScope)
open LaverNativeSourcePatch (pathCtx)
open GuardedSequentEditor.Patch

theorem admissionDomain (k : Nat) :
    Capability.Reduction.CompilerExactDomain (fun r : Root => 1 < k ∧ r.context.length = k ∧
      (infer r.context r.original).isSome = true) (sourceAdmission k).compile :=
  Capability.Reduction.domain_ofCheckedCompiler (sourceAdmission k)

theorem admissionOutput (k : Nat) :
    Capability.Reduction.CompilerOutputSound (fun r i => i.root = r) (sourceAdmission k).compile :=
  Capability.Reduction.sound_ofCheckedCompiler (sourceAdmission k)

theorem editDomain (k : Nat) :
    Capability.Reduction.CompilerExactDomain (fun r : Request k => Nonempty (Edit r.input r.site r.replacement))
      (editCompiler k).compile :=
  Capability.Reduction.domain_ofCheckedCompiler (editCompiler k)

theorem editOutput (k : Nat) :
    Capability.Reduction.CompilerOutputSound (fun r e =>
        e.after.root.context = r.input.root.context ∧
        e.after.sequent = r.input.sequent ∧ e.after.goal = r.input.goal ∧
        lookupScope r.input.root r.site = some (pathCtx r.input.root.context e.frames,e.old) ∧
        lookupScope e.after.root r.site = some (pathCtx r.input.root.context e.frames,r.replacement))
      (editCompiler k).compile :=
  Capability.Reduction.sound_ofCheckedCompiler (editCompiler k)

end Editor

namespace Wallet
open OrdinalAnalysisAdaptersAccounting436

theorem historyUpper : Capability.Resource.HistoryCostUpper admitted Prod.fst queueAccounting.bound :=
  Capability.Resource.upper_ofHistoryAccounting queueAccounting

end Wallet

namespace Paid
open OrdinalAnalysisAdaptersPaidScripts436

theorem legal : Capability.Notation.LegalCheckExact markOrder markDecisions.legalCheck :=
  Capability.Notation.legalCheck_ofDecisionOps markDecisions

theorem compare : Capability.Notation.ComparisonCheckExact markOrder markDecisions.lessCheck :=
  Capability.Notation.compareCheck_ofDecisionOps markDecisions

theorem irrefl : Capability.Notation.OrderIrreflexive markOrder := Capability.Notation.irrefl_ofWellFounded markWF

def typedLegal := Capability.Realization.typedLegal_ofTypedNumericalOrder markPR
def typedCompare := Capability.Realization.typedCompare_ofTypedNumericalOrder markPR

theorem descentLegal (g w : Nat) :
    Capability.Reduction.DescentLegal (fun _ : BackedDial => True) markOrder (dialDescent g w).quote :=
  Capability.Reduction.legal_ofDescentSpec (dialDescent g w)

theorem descentStrict (g w : Nat) :
    Capability.Reduction.DescentStrict (fun _ : BackedDial => True) (fun y x => StockSponsor.Live.Falls y.val x.val)
      markOrder (dialDescent g w).quote :=
  Capability.Reduction.strict_ofDescentSpec (dialDescent g w)

end Paid

#print axioms Clock.legal
#print axioms Clock.compare
#print axioms Clock.allTrans
#print axioms Clock.allComparable
#print axioms Clock.historyTrans
#print axioms Clock.historyComparable
#print axioms Clock.allIrreflexive
#print axioms Clock.historyIrreflexive
#print axioms Clock.typedLegal
#print axioms Clock.typedCompare
#print axioms Clock.rootlessNumericExact
#print axioms Clock.compare_dictionary
#print axioms Clock.compare_dictionary_exact
#print axioms Source.finiteCheckerSound
#print axioms Source.finiteCheckerComplete
#print axioms Source.unionCheckerSound
#print axioms Source.unionCheckerComplete
#print axioms Guarded.stockDomain
#print axioms Guarded.stockOutput
#print axioms Guarded.compile_dictionary
#print axioms Editor.admissionDomain
#print axioms Editor.admissionOutput
#print axioms Editor.editDomain
#print axioms Editor.editOutput
#print axioms Wallet.historyUpper
#print axioms Paid.legal
#print axioms Paid.compare
#print axioms Paid.irrefl
#print axioms Paid.typedLegal
#print axioms Paid.typedCompare
#print axioms Paid.descentLegal
#print axioms Paid.descentStrict

end OrdinalAnalysisAdaptersGranular436
