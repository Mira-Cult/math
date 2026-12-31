import ParameterFreeReadersCoding.RecEvalFrames
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open _root_.ParameterFreeReaders.Buchholz.ID.Candidates.ND (Derives hyp weaken)
open Aperture.Bridge Aperture.KB
open PRSource
variable {B : Bank}

/-- Actual recursion typing fundamental rule in arbitrary arithmetic
candidate A. The source derivation runs the original CEK recursion
frames, with literal numeric induction on the remaining loop count. -/
def recFundamentalCore (history : PR 2) (p : PR 3) (i n z st : Nat) (A : Formula)
    (e : NTerm) (ρ : Nat→NTerm)
    (hB : B.operator i=configOperator i stepSymbol) (hi : i<B.operators.length) :
    Derives B (runtimeTruth history p)
      [comp (codedRuntimeSymbols i) (recNumeralPred (codedRuntimeSymbols i)) (.num n) e ρ,
       comp (codedRuntimeSymbols i) A (.num z) e ρ,
       comp (codedRuntimeSymbols i) (stepCandidate (codedRuntimeSymbols i) A) (.num st) e ρ]
      (comp (codedRuntimeSymbols i) A (.num (pack [7,n,z,st])) e ρ) := by
  let s := codedRuntimeSymbols i
  apply compIntro s A (.num (pack [7,n,z,st])) e ρ
  simp only [List.map_cons,List.map_nil,compRename]
  let e' := e.rename Nat.succ
  let ρ' := shiftAssignment ρ
  let Γ := [inst (good s A) (.var 0) ρ',
    comp s (recNumeralPred s) (.num n) e' ρ',comp s A (.num z) e' ρ',
    comp s (stepCandidate s A) (.num st) e' ρ']
  change Derives B (runtimeTruth history p) Γ (evalOK s (.num (pack [7,n,z,st])) e' (.var 0))
  apply withGraph (runtimeParity history p) recNFrame [.num z,.num st,e',.var 0] rfl
  simp only [Γ,List.map_cons,List.map_nil,instRename,compRename,graphBody,evalOK_rename]
  let e'' := e'.rename Nat.succ
  let ρ'' := shiftAssignment ρ'
  let G := graphAtom recNFrame [.num z,.num st,e'',.var 1] (.var 0)
  let Γ' := [G,inst (good s A) (.var 1) ρ'',comp s (recNumeralPred s) (.num n) e'' ρ'',
    comp s A (.num z) e'' ρ'',comp s (stepCandidate s A) (.num st) e'' ρ'']
  change Derives B (runtimeTruth history p) Γ' (evalOK s (.num (pack [7,n,z,st])) e'' (.var 1))
  have g : Derives B (runtimeTruth history p) Γ' (inst (good s (recNumeralPred s)) (.var 0) ρ'') :=
    useRoster (recNGoodCore (B:=B) history p i z st A e'' (.var 1) (.var 0) ρ'' hB hi)
      (.cons (hyp (by simp [Γ',s])) (.cons (hyp (by simp [Γ',s]))
        (.cons (hyp (by simp [Γ',s])) (.cons (hyp (by simp [Γ',G])) .nil))))
  have d := compElim s (recNumeralPred s) (.num n) e'' (.var 0) ρ'' Γ' (hyp (by simp [Γ'])) g
  apply useBack [G] (recEvalBack history p i n z st hB hi e'' (.var 1) (.var 0)) d
  intro a ha
  rcases List.mem_singleton.mp ha with rfl
  exact hyp (by simp [Γ'])

#print axioms recFundamentalCore
end ParameterFreeReaders.Buchholz.ID.Candidates
