import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinMasterCutStock
import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinCombinedCapability
set_option autoImplicit false
namespace FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation
open Z3Source Aperture.Bridge Aperture.Formula
open OrdinalAnalysis
noncomputable section

def codeFormula (p : PR 2) : Fm := WO (formula p)
def codePadded (p : PR 2) : Order Nat := ⟨fun _=>True,fun a b=>test p a b=1⟩

theorem codeMeaning (p : PR 2) :
    Capability.Justification.FormulaMeaning ClassicalBuchholz.FullObject.fullTruth
      (codeFormula p) (WellFoundedSpec (codePadded p)) := by
  constructor
  constructor
  · intro h
    have hf := (wellOrderFormula p (fun _=>0) (fun _ _=>False)).mp (h _ _)
    constructor
    rw [wellFounded_iff_isEmpty_descending_chain]
    constructor
    intro ⟨f,hf'⟩
    obtain ⟨i,hi⟩ := hf (fun n=>(f n).val)
    exact hi (hf' i)
  · intro h v s
    apply (wellOrderFormula p v s).mpr
    intro f
    by_contra! hdesc
    have e:=wellFounded_iff_isEmpty_descending_chain.mp h.wf
    exact e.false ⟨fun i=>⟨f i,trivial⟩,hdesc⟩

def codeObjectWF (p : PR 2) (k : Nat) (h : ∃ q : Pf,infer (Ctx.empty k) q=some ⟨[],[codeFormula p]⟩) :
    Capability.Justification.ObjectWF (stockBase k) (codePadded p)
      ClassicalBuchholz.FullObject.fullTruth (codeFormula p) where
  meaning:=codeMeaning p
  derivation:=⟨Classical.choose h,(ArithmeticCalculus.admitClosed_exact k _ _).mpr (Classical.choose_spec h)⟩

def masterObjectWF (N k : Nat) (bound : N+2≤k) :=
  codeObjectWF (Codes.masterComparator N) k (combinedMasterStock N k bound)

namespace Host
theorem combinedMasterWF (N : Nat) : WellFounded (before (Codes.combinedMaster N)) := by
  let h:=combinedMasterStock N (N+2) (Nat.le_refl _)
  let i : Aperture.Tier.Source.Target.Input (N+2) :=
    ⟨Codes.masterComparator N,Classical.choose h,Classical.choose_spec h⟩
  exact Aperture.Tier.Source.Target.wellFounded i
end Host

#print axioms masterObjectWF
#print axioms Host.combinedMasterWF
end
end FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation

