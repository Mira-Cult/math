import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinCombinedStock
import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.FullCapability
set_option autoImplicit false
namespace FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation
open Z3Source Aperture.Bridge Aperture.Formula
open OrdinalAnalysis
noncomputable section

def stockBase (k : Nat) : NamedBase where
  name := "Z_"++toString k++" (finite-order Stock calculus)"
  presentation := {
    Formula := Fm
    Proof := Pf
    checks := fun p f=>(ArithmeticCalculus.admitClosed k p f).isSome
    proves := fun p f=>infer (Ctx.empty k) p=some ⟨[],[f]⟩
    checkExact := ArithmeticCalculus.admitClosed_exact k
  }
  implies := .imp

def combinedFormula (g n : Nat) : Fm := WO (formula (Codes.comparator g n))
def combinedPadded (g n : Nat) : Order Nat :=
  ⟨fun _=>True,fun a b=>test (Codes.comparator g n) a b=1⟩

theorem combinedMeaning (g n : Nat) :
    Capability.Justification.FormulaMeaning ClassicalBuchholz.FullObject.fullTruth
      (combinedFormula g n) (WellFoundedSpec (combinedPadded g n)) := by
  constructor
  constructor
  · intro h
    have hf := (wellOrderFormula (Codes.comparator g n) (fun _=>0) (fun _ _=>False)).mp (h _ _)
    constructor
    rw [wellFounded_iff_isEmpty_descending_chain]
    constructor
    intro ⟨f,hf'⟩
    obtain ⟨i,hi⟩ := hf (fun n=>(f n).val)
    exact hi (hf' i)
  · intro h v s
    apply (wellOrderFormula (Codes.comparator g n) v s).mpr
    intro f
    by_contra! hdesc
    have e:=wellFounded_iff_isEmpty_descending_chain.mp h.wf
    exact e.false ⟨fun i=>⟨f i,trivial⟩,hdesc⟩

def combinedObjectWF (g n k : Nat) (bound : g+2≤k) :
    Capability.Justification.ObjectWF (stockBase k) (combinedPadded g n)
      ClassicalBuchholz.FullObject.fullTruth (combinedFormula g n) where
  meaning:=combinedMeaning g n
  derivation:=⟨Classical.choose (combinedStock g n k bound),
    (ArithmeticCalculus.admitClosed_exact k _ _).mpr (Classical.choose_spec (combinedStock g n k bound))⟩

#print axioms combinedObjectWF
end
end FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation

