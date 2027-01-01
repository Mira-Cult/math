import OrdinalAnalysisAdaptersPAClockReflection436.FullSourceMacroCode
import OrdinalAnalysisAdaptersPAClockReflection436.ResourceIdentityFinalRule
import OrdinalAnalysisAdaptersPAClockReflection436.MacroCanonicalReply
import OrdinalAnalysisAdaptersPAClockReflection436.PairedProperResource
import OrdinalAnalysisAdaptersPAClockReflection436.PairedPrefixStepRead
set_option autoImplicit false
set_option warningAsError true
namespace PALogic.Spec.PA.Signed.Preproof.CompleteSource
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.LiteralDiagonal.Model Aperture.PRA.LiteralDiagonal.StepDown
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Preproof
open PALogic.Spec.PA.Signed.MacroPrefix
open BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Model
variable {M:Type}[Ops M][Model M]

/-- Actual normalized dual-identity proof state (source substitution
instances). This is a separate source row, with its own literal
guard and resource-aware rank, not an arbitrary proof-table oracle. -/
def pairedNode {k:Nat}(s d:PR k):PR k:=
  node (constant 7) (one PairedProper.endPR s) (one PairedProper.rankPR s)
    .zero .zero (pair (constant 11) s) d .zero .zero
def pairedNodeM (s d:M):M:=at2 (pairedNode (.proj 0) (.proj 1)) s d
def pairedCheckPR:PR 1:=
  let t:=SourceLeaf.familyP
  let s:=SourceLeaf.stateP
  let d:=auxP
  eqIf t (constant 11)
    (eqIf (pairedNode s d) (.proj 0) (one PairedProper.guardPR s) .zero) .zero

/-- The real original all-elimination and equality-substitution
logical prefix is admitted as a separate tagged source state. -/
def prefixNode {k:Nat}(s d:PR k):PR k:=
  node (constant 7) (one PairedPrefix.endPR s) (one PairedPrefix.rankPR s)
    .zero .zero (pair (constant 12) s) d .zero .zero
def prefixNodeM (s d:M):M:=at2 (prefixNode (.proj 0) (.proj 1)) s d
def prefixCheckPR:PR 1:=
  let t:=SourceLeaf.familyP
  let s:=SourceLeaf.stateP
  let d:=auxP
  eqIf t (constant 12)
    (eqIf (prefixNode s d) (.proj 0) (two PairedPrefix.guardPR s d) .zero) .zero
/-- Extends prior literal leaf checker by the genuine paired families. -/
def leafCheckPR:PR 1:=eqIf FullSource.leafCheckPR (constant 1) (constant 1)
  (eqIf pairedCheckPR (constant 1) (constant 1) prefixCheckPR)

def leafCapPR:PR 1:=
  let t:=SourceLeaf.familyP
  let s:=SourceLeaf.stateP
  let d:=auxP
  eqIf t (constant 11)
    (normMaxPR (one MacroPrefix.crossBudgetPR d) (normMaxPR (crossBudgetPR d) (one PairedProper.capPR s)))
    (eqIf t (constant 12)
      (normMaxPR (one MacroPrefix.crossBudgetPR d) (normMaxPR (crossBudgetPR d) (one PairedPrefix.capPR s)))
      FullSource.leafCapPR)

def pairedChild {k:Nat}(s i d:PR k):PR k:=
  let q:=two PairedProper.nextPayloadPR s i
  let child:=eqIf (two PairedProper.nextKindPR s i) (constant 1) q (pairedNode q d)
  SmallPadding.pad child .zero (two PairedProper.targetTailPR s i) .zero (two PairedProper.childTailPR s i)

def prefixChild {k:Nat}(s i d:PR k):PR k:=
  let kind:=two PairedPrefix.nextKindPR s i
  let raw:=two PairedPrefix.nextPayloadPR s i
  let child:=chooseZero kind (prefixNode raw d)
    (eqIf kind (constant 1) (pairedNode raw d) raw)
  SmallPadding.pad child .zero (two PairedPrefix.targetTailPR s i) .zero (two PairedPrefix.childTailPR s i)

def pairedFrameChoice {k:Nat}(t:PR k)(y z:PR k):PR k:=
  eqIf t (constant 7) y (eqIf t (constant 9) y z)
def prefixEntry {k:Nat}(s:PR k):PR k:=PairedPrefix.mk .zero s
def prefixEntryReceipt {k:Nat}(s:PR k):PR k:=
  NormalizedIdentity.at4Expr SmallRank.receiptPR (inc (one MP.twiceHeightPR s)) .zero .zero
    (one PairedPrefix.tailPR (prefixEntry s))

/-- Final selected rule includes one real true terminal atom from
the resource-aware identity leaf, and canonicalizes just ignored
unary branch indices in normalized logical prefixes. -/
def rulePR:PR 2:=
  let p:PR 2:=.proj 0
  let i:PR 2:=.proj 1
  let s:=one SourceLeaf.stateP p
  let t:=one SourceLeaf.familyP p
  chooseZero t (pairedFrameChoice (SourceLeaf.sourceTag s) (NormalizedIdentity.view (constant 7) .zero .zero .zero) FullSource.rulePR)
    (eqIf t (constant 12) (two PairedPrefix.rulePR s i)
    (eqIf t (constant 11) (two PairedProper.rulePR s i)
    (eqIf t (constant 2) (two ResourceIdentity.finalRulePR s i)
      (FullSource.macroChoice t
        (fun _ m=>two (NormalizedMacro.rulePR m.rawFamily) s (two (NormalizedMacro.canonicalReplyPR m.rawFamily) s i))
        FullSource.rulePR))))

def predPR:PR 2:=
  let p:PR 2:=.proj 0
  let i:PR 2:=.proj 1
  let s:=one SourceLeaf.stateP p
  let t:=one SourceLeaf.familyP p
  let d:=one auxP p
  chooseZero t (pairedFrameChoice (SourceLeaf.sourceTag s) (prefixNode (prefixEntry s) d) FullSource.predPR)
    (eqIf t (constant 12) (prefixChild s i d)
    (eqIf t (constant 11) (pairedChild s i d)
    (FullSource.macroChoice t
      (fun n m=>FullSource.macroChild n m s (two (NormalizedMacro.canonicalReplyPR m.rawFamily) s i) d)
      FullSource.predPR)))

def receiptPR:PR 2:=
  let p:PR 2:=.proj 0
  let i:PR 2:=.proj 1
  let s:=one SourceLeaf.stateP p
  let t:=one SourceLeaf.familyP p
  chooseZero t (pairedFrameChoice (SourceLeaf.sourceTag s) (prefixEntryReceipt s) FullSource.receiptPR)
    (eqIf t (constant 12) (two PairedPrefix.receiptPR s i)
    (eqIf t (constant 11) (two PairedProper.receiptPR s i)
    (FullSource.macroChoice t
      (fun _ m=>two (NormalizedMacro.receiptPR m.rawFamily) s (two (NormalizedMacro.canonicalReplyPR m.rawFamily) s i))
      FullSource.receiptPR)))
end PALogic.Spec.PA.Signed.Preproof.CompleteSource
