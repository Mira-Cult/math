import OrdinalAnalysis
import ArithmeticCalculus

set_option autoImplicit false
namespace OrdinalAnalysisAdapters436.ArithmeticSource
open OrdinalAnalysis
open ArithmeticCalculus

/-- Exact closed source admission at the literal context level.
This is not the weak-base PRA decrease theorem of an analysis. -/
def finitePresentation (n : Nat) : Operational.WeakBasePresentation where
  Formula := Fm
  Proof := Pf
  checks p a := (admitClosed n p a).isSome
  proves p a := infer (Ctx.empty n) p = some ⟨[],[a]⟩
  checkExact := admitClosed_exact n

def checkedFinite {n : Nat} {a : Fm} (d : ClosedDerivation n a) :
    ObjectProof (finitePresentation n).checks a :=
  ⟨d.proof, (admitClosed_exact n d.proof a).2 d.checked⟩

/-- Exact finite-support source union: the proof is accepted at some
finite source level, not by a new omega-language proof checker. -/
def omegaPresentation : Operational.WeakBasePresentation where
  Formula := Fm
  Proof := Pf
  checks p a := decide (uniformCheck p = some ⟨[],[a]⟩)
  proves p a := ∃ k, infer (Ctx.empty k) p = some ⟨[],[a]⟩
  checkExact p a := by
    rw [decide_eq_true_eq]
    exact uniform_admission_iff p ⟨[],[a]⟩

def checkedOmega {a : Fm} (p : Pf)
    (h : ∃ k, infer (Ctx.empty k) p = some ⟨[],[a]⟩) :
    ObjectProof omegaPresentation.checks a :=
  ⟨p,(omegaPresentation.checkExact p a).2 h⟩

/-- Same original proof and conclusion at any larger finite source level. -/
def liftFinite {n k : Nat} {a : Fm} (d : ClosedDerivation n a)
    (h : n ≤ k) : ObjectProof (finitePresentation k).checks a :=
  checkedFinite (d.embedAbove h)

#print axioms finitePresentation
#print axioms checkedFinite
#print axioms omegaPresentation
#print axioms checkedOmega
#print axioms liftFinite
end OrdinalAnalysisAdapters436.ArithmeticSource
