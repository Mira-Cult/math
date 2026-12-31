import ParameterFreeReadersCoding.SimpleReaderSource
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option maxRecDepth 128
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open Aperture.Bridge Aperture.KB ParameterFreeReaders.Numeric
open _root_.ParameterFreeReaders.Buchholz.ID.Candidates.ND (Derives hyp theoremIn allElim impElim)
variable {B : Bank}

/-- Terminal continuation is good for every literal candidate template. -/
def terminalGood (history : PR 2) (p : PR 3) (i : Nat) (C : Formula) (ρ : Nat→NTerm)
    (hB : B.operator i=configOperator i stepSymbol) (hi : i<B.operators.length) :
    Derives B (runtimeTruth history p) [] (inst (good (codedRuntimeSymbols i) C) (.num (pack [0])) ρ) := by
  apply goodIntro
  exact theoremIn (terminalDone history p i hB hi (.var 0))

/-- Every closed simply typed finite reader in the fragment has an
actual ordinary finite ID proof of configuration accessibility. -/
def SimpleTyped.configSource (history : PR 2) (p : PR 3) (i : Nat)
    (hB : B.operator i=configOperator i stepSymbol) (hi : i<B.operators.length)
    {t : ParameterFreeReaders.Term} {A : SimpleTy} (d : SimpleTyped [] t A) :
    StandardProof B (runtimeTruth history p) [.row i (.num (configCode (.eval t [] .done))) true] := by
  let s:=codedRuntimeSymbols i
  let ρ : Nat→NTerm := fun _=>.num 0
  let C:=A.pred s
  let h:=SimpleTyped.source history p i hB hi d (.num 0) ρ
  let g:=terminalGood history p i C ρ hB hi
  have hE : Derives B (runtimeTruth history p) [] (evalOK s (.num (termCode t)) (.num 0) (.num (pack [0]))) :=
    compElim s C (.num (termCode t)) (.num 0) (.num (pack [0])) ρ [] h g
  let c := configCode (.eval t [] .done)
  have e : c=pack [0,termCode t,0,pack [0]] := by simp only [c,configCode,envCode_nil,stackCode]
  change Derives B (runtimeTruth history p) [] (graphOK i 11 [.num (termCode t),.num 0,.num (pack [0])]) at hE
  have hA:=allElim (.num c) hE
  change Derives B (runtimeTruth history p) [] (_root_.ParameterFreeReaders.Buchholz.ID.Candidates.ND.imp
    (.arith 11 [.num (termCode t),.num 0,.num (pack [0]),.num c] true) (.row i (.num c) true)) at hA
  have hG : Derives B (runtimeTruth history p) [] (.arith 11 [.num (termCode t),.num 0,.num (pack [0]),.num c] true) := by
    apply theoremIn
    apply StandardProof.arithmetic
    intro env
    change runtimeTruth history p 11 [termCode t,0,pack [0],c]=true
    exact (truthEval _ _ _ _ _ _).mpr e
  exact impElim hA hG

#print axioms SimpleTyped.configSource
end ParameterFreeReaders.Buchholz.ID.Candidates
