import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.GeneralIterationStock
import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.FullCapability
set_option autoImplicit false
namespace ClassicalBuchholz.GeneralObject
open Z3Source Aperture.Bridge Aperture.Formula
open OrdinalAnalysis
open ClassicalBuchholz.GeneralNumeric
open ClassicalBuchholz.FullObject (Z2Base fullTruth)
noncomputable section

def literalStageOrder (n : Nat) : Order Nat :=
  ⟨fun _=>True,fun a b=>test (iteratePrograms n).padded a b=1⟩
def literalStageFormula (n : Nat) : Fm := WO (formula (iteratePrograms n).padded)

theorem literalStageMeaning (n : Nat) : Capability.Justification.FormulaMeaning fullTruth
    (literalStageFormula n) (WellFoundedSpec (literalStageOrder n)) := by
  constructor
  constructor
  · intro h
    have hf := (wellOrderFormula (iteratePrograms n).padded (fun _=>0) (fun _ _=>False)).mp (h _ _)
    constructor
    rw [wellFounded_iff_isEmpty_descending_chain]
    constructor
    intro ⟨g,hg⟩
    obtain ⟨i,hi⟩ := hf (fun m=>(g m).val)
    exact hi (hg i)
  · intro h v s
    apply (wellOrderFormula (iteratePrograms n).padded v s).mpr
    intro g
    by_contra! hdesc
    have e:=wellFounded_iff_isEmpty_descending_chain.mp h.wf
    exact e.false ⟨fun i=>⟨g i,trivial⟩,hdesc⟩

def literalStageObjectWF (n : Nat) : Capability.Justification.ObjectWF Z2Base
    (literalStageOrder n) fullTruth (literalStageFormula n) where
  meaning := literalStageMeaning n
  derivation := ⟨Classical.choose (Z2iterateStock n),
    (ArithmeticCalculus.admitClosed_exact 2 _ _).mpr (Classical.choose_spec (Z2iterateStock n))⟩

#print axioms literalStageMeaning
#print axioms literalStageObjectWF
end
end ClassicalBuchholz.GeneralObject
