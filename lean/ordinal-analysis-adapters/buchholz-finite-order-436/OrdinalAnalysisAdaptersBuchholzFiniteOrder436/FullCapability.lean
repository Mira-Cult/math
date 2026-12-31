import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.FullObjectWO
import OrdinalAnalysis.Justification
import ArithmeticCalculus.Admission
set_option autoImplicit false
namespace ClassicalBuchholz.FullObject
open Z3Source Aperture.Bridge Aperture.Formula
open ClassicalBuchholz.FullNumeric
open OrdinalAnalysis
noncomputable section

/-- Same actual source checker, without a new proof calculus. -/
def Z2Base : NamedBase where
  name := "Z₂ (finite-order Stock calculus)"
  presentation := {
    Formula := Fm
    Proof := Pf
    checks := fun p f=>(ArithmeticCalculus.admitClosed 2 p f).isSome
    proves := fun p f=>infer (Ctx.empty 2) p=some ⟨[],[f]⟩
    checkExact := ArithmeticCalculus.admitClosed_exact 2
  }
  implies := .imp

def fullFormula : Fm := WO (formula paddedCompare)
def fullTruth (p : Fm) : Prop := ∀ v : Val, ∀ s : Sets, holds v s p
def fullPadded : Order Nat := ⟨fun _=>True,fun a b=>test paddedCompare a b=1⟩

theorem fullMeaning : Capability.Justification.FormulaMeaning fullTruth fullFormula
    (WellFoundedSpec fullPadded) := by
  constructor
  constructor
  · intro h
    have hf := (wellOrderFormula paddedCompare (fun _=>0) (fun _ _=>False)).mp (h _ _)
    constructor
    rw [wellFounded_iff_isEmpty_descending_chain]
    constructor
    intro ⟨g,hg⟩
    obtain ⟨i,hi⟩ := hf (fun n=>(g n).val)
    exact hi (hg i)
  · intro h v s
    apply (wellOrderFormula paddedCompare v s).mpr
    intro g
    by_contra! hdesc
    have e:=wellFounded_iff_isEmpty_descending_chain.mp h.wf
    exact e.false ⟨fun i=>⟨g i,trivial⟩,hdesc⟩

noncomputable def fullObjectWF : Capability.Justification.ObjectWF Z2Base fullPadded fullTruth fullFormula where
  meaning := fullMeaning
  derivation := ⟨Classical.choose omegaIndexStock,
    (ArithmeticCalculus.admitClosed_exact 2 _ _).mpr (Classical.choose_spec omegaIndexStock)⟩

#print axioms fullMeaning
#print axioms fullObjectWF
end
end ClassicalBuchholz.FullObject
