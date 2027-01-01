import OrdinalAnalysisAdaptersPAClockReflection436.UnifiedSourceLeafCode
import OrdinalAnalysisAdaptersPAClockReflection436.MacroCap
import OrdinalAnalysisAdaptersPAClockReflection436.ArithmeticProperEntry
set_option autoImplicit false
set_option warningAsError true
namespace PALogic.Spec.PA.Signed.Preproof.FullSource
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.LiteralDiagonal.Model Aperture.PRA.LiteralDiagonal.StepDown
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Preproof
open PALogic.Spec.PA.Signed.MacroPrefix
open BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Model
variable {M:Type}[Ops M][Model M]

/-- Fixed source row roster; its keys are the original literal
Hilbert checker tags, not an enumeration of proofs. -/
def macros : List (Nat×SourceMacro) :=
  [(5,.k1),(6,.k2),(7,.k3),(8,.allDist),(9,.allVacuous)]
def macroChoice {k:Nat}(t:PR k)(f:Nat→SourceMacro→PR k)(z:PR k):PR k:=
  UnifiedSource.switch t (macros.map (fun ⟨n,m⟩=> (n,f n m))) z
def sourceChoice {k:Nat}(t:PR k)(f:Nat→SourceMacro→PR k)(z:PR k):PR k:=
  UnifiedSource.switch t (macros.map (fun ⟨n,m⟩=> (m.sourceTag,f n m))) z
def macroNode {k:Nat}(t:Nat)(m:SourceMacro)(s d:PR k):PR k:=
  node (constant 7) (one (NormalizedMacro.endPR m.rawFamily) s) (one (NormalizedMacro.rankPR m.rawFamily) s)
    .zero .zero (pair (constant t) s) d .zero .zero
def macroNodePR (t:Nat)(m:SourceMacro):PR 2:=macroNode t m (.proj 0) (.proj 1)
def macroNodeM (t:Nat)(m:SourceMacro)(s d:M):M:=at2 (macroNodePR t m) s d

/-- Arithmetic proof leaves use their original literal truth-reduction
state, with no selected proof search. -/
def arithNode {k:Nat}(s d:PR k):PR k:=
  node (constant 7) (one Arithmetic.Proper.endPR s) (one Arithmetic.Proper.rankPR s)
    .zero .zero (pair (constant 10) s) d .zero .zero
def arithNodeM (s d:M):M:=at2 (arithNode (.proj 0) (.proj 1)) s d

def arithCheckPR:PR 1:=
  let t:=SourceLeaf.familyP
  let s:=SourceLeaf.stateP
  let d:=auxP
  eqIf t (constant 10)
    (eqIf (arithNode s d) (.proj 0) (one Arithmetic.Proper.guardPR s) .zero) .zero

def arithSourceTags : List Nat := [8,10,11,12,13,14,15,16,17]
def arithChoice {k:Nat}(t:PR k)(y z:PR k):PR k:=
  UnifiedSource.switch t (arithSourceTags.map (fun a=>(a,y))) z

/-- New macro leaves extend the exact previously admitted source leaves.
The initial identity-dispatch branch is literal checker inclusion. -/
def macroCheckPR:PR 1:=
  let t:=SourceLeaf.familyP
  let s:=SourceLeaf.stateP
  let d:=auxP
  macroChoice t (fun n m=>eqIf (macroNode n m s d) (.proj 0) (one (NormalizedMacro.guardPR m.rawFamily) s) .zero) .zero
def leafCheckPR:PR 1:=eqIf UnifiedSource.leafCheckPR (constant 1) (constant 1)
  (eqIf macroCheckPR (constant 1) (constant 1) arithCheckPR)

def entryState {k:Nat}(m:SourceMacro)(s:PR k):PR k:=
  three m.entryPR (one MP.formP s) (one MP.envP s) (one GroundedMP.frameEndPR s)
def entryNode {k:Nat}(t:Nat)(m:SourceMacro)(s d:PR k):PR k:=macroNode t m (entryState m s) d
def entryReceipt {k:Nat}(m:SourceMacro)(s:PR k):PR k:=
  NormalizedIdentity.at4Expr SmallRank.receiptPR (inc (one MP.twiceHeightPR s)) .zero .zero (one (NormalizedMacro.tailPR m.rawFamily) (entryState m s))

/-- Actual original frame admits the finite macro by one paid access
step. The entry has the same sequent and strictly smaller ordinal.
No fictitious same-rank dispatch step. -/
def frameRule {k:Nat}(s i:PR k):PR k:=
  sourceChoice (SourceLeaf.sourceTag s)
    (fun _ _=>NormalizedIdentity.view (constant 7) .zero .zero .zero)
    (arithChoice (SourceLeaf.sourceTag s) (NormalizedIdentity.view (constant 7) .zero .zero .zero) (UnifiedSource.frameRule s i))
def framePred {k:Nat}(s i d:PR k):PR k:=
  sourceChoice (SourceLeaf.sourceTag s) (fun n m=>entryNode n m s d) (arithChoice (SourceLeaf.sourceTag s) (arithNode (one Arithmetic.Proper.frameEntryPR s) d) (UnifiedSource.framePred s i d))
def frameReceipt {k:Nat}(s i d:PR k):PR k:=
  sourceChoice (SourceLeaf.sourceTag s) (fun _ m=>entryReceipt m s) (arithChoice (SourceLeaf.sourceTag s) (one Arithmetic.Proper.entryReceiptPR s) (UnifiedSource.frameReceipt s i d))

def macroChild {k:Nat}(t:Nat)(m:SourceMacro)(s i d:PR k):PR k:=
  let f:=m.rawFamily
  let a:=two (NormalizedMacro.nextKindPR f) s i
  let p:=two (NormalizedMacro.nextPayloadPR f) s i
  let q:=chooseZero a (macroNode t m p d)
    (eqIf a (constant 1) (UnifiedSource.leafNode (constant 2) p d) p)
  SmallPadding.pad q .zero (two (NormalizedMacro.commonTailPR f) s i) .zero (two (NormalizedMacro.childTailPR f) s i)

def arithChild {k:Nat}(s i d:PR k):PR k:=
  let c:=arithNode (two Arithmetic.Proper.nextPayloadPR s i) d
  eqIf (one first (two Arithmetic.arithRulePR s i)) (constant 1)
    (SmallPadding.pad c .zero (one Arithmetic.Proper.commonTailPR s) .zero
       (two Arithmetic.Proper.childTailPR s i)) c

def leafCapPR:PR 1:=
  let t:=SourceLeaf.familyP
  let s:=SourceLeaf.stateP
  let d:=auxP
  let own:=macroChoice t (fun _ m=>one (NormalizedMacro.capPR m.rawFamily) s)
    (eqIf t (constant 10) (one Arithmetic.Proper.capPR s) UnifiedSource.leafCapPR)
  normMaxPR (one MacroPrefix.crossBudgetPR d) (normMaxPR (crossBudgetPR d) own)

def rulePR:PR 2:=
  let p:PR 2:=.proj 0
  let i:PR 2:=.proj 1
  let s:=one SourceLeaf.stateP p
  let t:=one SourceLeaf.familyP p
  chooseZero t (frameRule s i) (macroChoice t (fun _ m=>two (NormalizedMacro.rulePR m.rawFamily) s i) (eqIf t (constant 10) (two Arithmetic.Proper.rulePR s i) UnifiedSource.rulePR))
def predPR:PR 2:=
  let p:PR 2:=.proj 0
  let i:PR 2:=.proj 1
  let s:=one SourceLeaf.stateP p
  let t:=one SourceLeaf.familyP p
  let d:=one auxP p
  chooseZero t (framePred s i d) (macroChoice t (fun n m=>macroChild n m s i d) (eqIf t (constant 10) (arithChild s i d) UnifiedSource.predPR))
def receiptPR:PR 2:=
  let p:PR 2:=.proj 0
  let i:PR 2:=.proj 1
  let s:=one SourceLeaf.stateP p
  let t:=one SourceLeaf.familyP p
  let d:=one auxP p
  chooseZero t (frameReceipt s i d) (macroChoice t (fun _ m=>two (NormalizedMacro.receiptPR m.rawFamily) s i) (eqIf t (constant 10) (two Arithmetic.Proper.receiptPR s i) UnifiedSource.receiptPR))

end PALogic.Spec.PA.Signed.Preproof.FullSource
