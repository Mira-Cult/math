import OrdinalAnalysisAdaptersPAClockReflection436.ReflectionFormula

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
namespace OrdinalAnalysis.PAReflection
open Aperture.PRA Aperture.PRA.Object Aperture.PRA.Quantified
open Aperture.Bridge Aperture.Code Aperture.Batch Aperture.KB
open PALogic.Spec.PA PALogic.Spec.PA.NumericSyntax
open PALogic.Spec.PA.Certificate.NumericalCheck
open PALogic.Spec.PA.NumericSyntax.SigmaReceipt (syntaxPR test3 syntaxExact)
attribute [local irreducible] syntaxPR freeOnlyPR checkedPR sentencePR

theorem reflectionModel {M : Type} [Ops M] [Model M] (verify : PR 3) (ν : Nat→M) :
    (reflectionFormula verify).holds ν ↔ ∀ f c s : M,
      at3 syntaxPR f Z s=S Z →
      at1 (one freeOnlyPR (one second (.proj 0))) f=S Z →
      at2 checkedPR c (at1 sentencePR f)=S Z →
      ∀ n : M, ∃ w r : M, at3 verify f (at2 packedTwo n w) r=S Z := by
  simp only [reflectionFormula,Formula.holds,isOne,Fm.holds,literalThree,Tm.valThree,Tm.valTwo,Tm.valSucc,Tm.valOne,Tm.valZero,Tm.val]
  rfl

theorem reflectionNumeric (verify : PR 3) : quantifiedTruth (reflectionFormula verify) ↔ ∀ f c s : Nat,
    test3 syntaxPR f 0 s=1 → unary freeOnlyPR (decode f).2=1 →
    test checkedPR c (unary sentencePR f)=1 →
    ∀ n,∃ w r, test3 verify f (pack [n,w]) r=1 := by
  have freeEq (f : Nat) : unary (one freeOnlyPR (one second (.proj 0))) f = unary freeOnlyPR (decode f).2 := by
    unfold unary;rw [runOne,runOne];change unary freeOnlyPR (unary second f)=_;rw [runSecond]
    rfl
  constructor
  · intro h f c s hf hv hc n
    have d := (reflectionModel verify (fun _ : Nat=>0)).mp (h _) f c s hf
    change unary (one freeOnlyPR (one second (.proj 0))) f=1 → _ at d
    rw [freeEq] at d
    obtain ⟨w,r,hr⟩ := d hv hc n
    change test3 verify f (test packedTwo n w) r=1 at hr
    rw [packedTwoExact] at hr
    exact ⟨w,r,hr⟩
  · intro h ν
    apply (reflectionModel verify ν).mpr
    intro f c s hf hv hc n
    change unary (one freeOnlyPR (one second (.proj 0))) f=1 at hv
    rw [freeEq] at hv
    obtain ⟨w,r,hr⟩ := h f c s hf hv hc n
    refine ⟨w,r,?_⟩
    change test3 verify f (test packedTwo n w) r=1
    rw [packedTwoExact]
    exact hr

end OrdinalAnalysis.PAReflection
