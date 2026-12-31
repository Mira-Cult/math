import ParameterFreeReadersCoding.RecLoopFrames
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open _root_.ParameterFreeReaders.Buchholz.ID.Candidates.ND (Derives hyp weaken)
open Aperture.Bridge Aperture.KB
open PRSource
variable {B : Bank}

def loopTemplate (i : Nat) (A : Formula) (ρ : Nat→NTerm) : Formula :=
  loopAll i A (.var 0) (shiftAssignment ρ)

theorem loopTemplateAt (i : Nat) (A : Formula) (ρ : Nat→NTerm) (n : NTerm) :
    (loopTemplate i A ρ).at n=loopAll i A n ρ := by
  simp only [loopTemplate,Formula.at,loopAllSubst,shiftAssignment,NTerm.shiftAt]
  rfl

theorem loopTemplateSucc (i : Nat) (A : Formula) (ρ : Nat→NTerm) :
    (loopTemplate i A ρ).shiftParams.at (NTerm.var 0).succ=
      loopAll i A (NTerm.var 0).succ (shiftAssignment ρ) := by
  simp only [loopTemplate,Formula.shiftParams,loopAllRename,Formula.at,loopAllSubst]
  congr 1
  funext q
  change (((ρ q).rename Nat.succ).rename (renLift Nat.succ)).subst (argSub (NTerm.var 0).succ)= (ρ q).rename Nat.succ
  cases ρ q <;> rfl

def loopBase (history : PR 2) (p : PR 3) (i : Nat) (A : Formula) (ρ : Nat→NTerm)
    (hB : B.operator i=configOperator i stepSymbol) (hi : i<B.operators.length) :
    Derives B (runtimeTruth history p) [] (loopAll i A (.num 0) ρ) := by
  apply loopIntro
  let ρ' := shiftAssignment (shiftAssignment (shiftAssignment (shiftAssignment ρ)))
  exact weaken (by simp [Sequent.Sub,ρ']) (loopPointZero history p i A (.var 3) (.var 2) (.var 1) (.var 0) ρ' hB hi)

def loopStep (history : PR 2) (p : PR 3) (i : Nat) (A : Formula) (ρ : Nat→NTerm)
    (hB : B.operator i=configOperator i stepSymbol) (hi : i<B.operators.length) :
    Derives B (runtimeTruth history p) [loopAll i A (.var 0) ρ]
      (loopAll i A (NTerm.var 0).succ ρ) := by
  apply loopIntro
  simp only [List.map_cons,List.map_nil,loopAllRename]
  let ρ' := shiftAssignment (shiftAssignment (shiftAssignment (shiftAssignment ρ)))
  change Derives B (runtimeTruth history p)
    [inst (good (codedRuntimeSymbols i) A) (.var 0) ρ',inst (stepCandidate (codedRuntimeSymbols i) A) (.var 1) ρ',
      inst A (.var 2) ρ',loopAll i A (.var 4) ρ']
    (loopOK i (.var 3) (NTerm.var 4).succ (.var 2) (.var 1) (.var 0))
  exact weaken (by simp [Sequent.Sub]) (loopPointSucc history p i A (.var 3) (.var 4) (.var 2) (.var 1) (.var 0) ρ' hB hi)

/-- Uniform literal induction on the actual remaining loop count.
All accumulator, counter, closure and continuation codes are
universally quantified in the source invariant. -/
def loopAllProof (history : PR 2) (p : PR 3) (i : Nat) (A : Formula) (ρ : Nat→NTerm)
    (hB : B.operator i=configOperator i stepSymbol) (hi : i<B.operators.length) (n : NTerm) :
    StandardProof B (runtimeTruth history p) [loopAll i A n ρ] := by
  rw [←loopTemplateAt i A ρ n]
  apply inductionTotal
  · rw [loopTemplateAt]
    exact loopBase history p i A ρ hB hi
  · rw [loopTemplateSucc]
    have d := loopStep history p i A (shiftAssignment ρ) hB hi
    exact .weaken (by simp [Sequent.Sub,loopTemplate]) d

#print axioms loopAllProof
end ParameterFreeReaders.Buchholz.ID.Candidates
