import ParameterFreeReadersCoding.LocalEnvironment
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open ParameterFreeReaders Aperture.Bridge Aperture.KB
open _root_.ParameterFreeReaders.Buchholz.ID.Candidates.ND (Derives hyp theoremIn weaken)
variable {B : Bank}

def numeralPred (s : RuntimeSymbols) : Formula := .arith s.numeral [.var 0] true

theorem numeralPredAt (i : Nat) (v : NTerm) (ρ : Nat→NTerm) : inst (numeralPred (codedRuntimeSymbols i)) v ρ=.arith 1 [v] true := rfl

theorem goodNumeralAt (i : Nat) (k : NTerm) (ρ : Nat→NTerm) :
    inst (good (codedRuntimeSymbols i) (numeralPred (codedRuntimeSymbols i))) k ρ=goodNatAt i k := by
  rw [instGood,numeralPredAt]; rfl

/-- Literal source numeral computation rule. -/
def numeralFundamental (history : PR 2) (p : PR 3) (i n : Nat) (e : NTerm) (ρ : Nat→NTerm)
    (hB : B.operator i=configOperator i stepSymbol) (hi : i<B.operators.length) :
    Derives B (runtimeTruth history p) [] (comp (codedRuntimeSymbols i) (numeralPred (codedRuntimeSymbols i)) (.num (pack [1,n])) e ρ) := by
  let s := codedRuntimeSymbols i
  apply compIntro s (numeralPred s) (.num (pack [1,n])) e ρ []
  let Γ : Sequent := [inst (good s (numeralPred s)) (.var 0) (shiftAssignment ρ)]
  change Derives B (runtimeTruth history p) Γ (evalOK s (.num (pack [1,n])) (e.rename Nat.succ) (.var 0))
  have hk : Derives B (runtimeTruth history p) Γ (inst (good s (numeralPred s)) (.var 0) (shiftAssignment ρ)) := hyp List.mem_cons_self
  have hv : Derives B (runtimeTruth history p) Γ (inst (numeralPred s) (.num (pack [0,n])) (shiftAssignment ρ)) := by
    rw [numeralPredAt]
    apply theoremIn
    apply StandardProof.arithmetic
    intro env
    change runtimeTruth history p 1 [pack [0,n]]=true
    rw [truthNumeral]; simp [unpack_pack]
  have hr := goodElim s (numeralPred s) (.var 0) (.num (pack [0,n])) (shiftAssignment ρ) Γ hk hv
  exact useBack [] (numeralBack history p i n hB hi (e.rename Nat.succ) (.var 0)) hr (fun a h=>False.elim (List.not_mem_nil h))

def drawCompFundamental (history : PR 2) (p : PR 3) (i : Nat) (e : NTerm) (ρ : Nat→NTerm)
    (hB : B.operator i=configOperator i stepSymbol) (hi : i<B.operators.length) :
    Derives B (runtimeTruth history p) [] (comp (codedRuntimeSymbols i) (numeralPred (codedRuntimeSymbols i)) (.num (pack [6])) e ρ) := by
  apply compIntro
  rw [goodNumeralAt]
  have d:=drawFundamental (B:=B) history p i hB hi (e.rename Nat.succ) (.var 0)
  exact .weaken (by simp [Sequent.Sub,NTerm.rename]) d

#print axioms numeralFundamental
#print axioms drawCompFundamental
end ParameterFreeReaders.Buchholz.ID.Candidates
