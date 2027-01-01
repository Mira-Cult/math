import OrdinalAnalysisAdaptersPAClockReflection436.ResourceIdentityProperRule
import OrdinalAnalysisAdaptersPAClockReflection436.EqualMPReceipt
import OrdinalAnalysisAdaptersPAClockReflection436.InductionLoopEqual
import OrdinalAnalysisAdaptersPAClockReflection436.InductionPrefixRank
import OrdinalAnalysisAdaptersPAClockReflection436.InductionResourceInvariant
import OrdinalAnalysisAdaptersPAClockReflection436.ResourceIdentityCapStep
import OrdinalAnalysisAdaptersPAClockReflection436.SourceEnvironmentCap
import OrdinalAnalysisAdaptersPAClockReflection436.SourceMarkerRetention

/-! Actual source-leaf code before the finite logical/arithmetic macro
rows are appended. The source frame is the original certificate
frame; no proof search or ordinal enumeration serves as its next
rule. Each receiving proof state is installed directly. -/
set_option autoImplicit false
set_option warningAsError true
namespace PALogic.Spec.PA.Signed.Preproof.UnifiedSource
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.LiteralDiagonal.Model
open Aperture.PRA.LiteralDiagonal.StepDown
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Preproof
open PALogic.Spec.PA.Signed.Induction
open PALogic.Spec.PA.Signed.Preproof.SourceLeaf (markerPR)
open BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Model
variable {M:Type}[Ops M][Model M]

/-- All dispatch tables have fixed finitely many cases. -/
def switch {k:Nat}(t:PR k):List (Nat×PR k)→PR k→PR k
  | [],z=>z
  | (n,p)::ps,z=>eqIf t (constant n) p (switch t ps z)
def andBit {k:Nat}(a b:PR k):PR k:=eqIf a (constant 1) b .zero

-- Families: 0 original checked frame, 1 live MP stage, 2 resource-aware
-- identity, 3 induction unary prefix, 4 actual finite induction chain.
def endCode {k:Nat}(t s:PR k):PR k:=
  switch t [(0,one GroundedMP.frameEndPR s),(1,one GroundedMP.endPR s),
    (2,one NormalizedIdentity.endPR s),(3,one ProperPrefix.endPR s),(4,one Induction.endPR s)] .zero
def rankCode {k:Nat}(t s:PR k):PR k:=
  switch t [(0,one SourceLeaf.frameRankPR s),(1,one NormalizedMP.rankPR s),
    (2,one NormalizedIdentity.rankPR s),(3,one ProperPrefix.rankPR s),(4,one ResourceRank.rankPR s)] .zero
def cutCode {k:Nat}(t d:PR k):PR k:=eqIf t (constant 2) .zero (syntaxBudgetPR d)
def fixedMarkers {k:Nat}(d w:PR k):PR k:=
  andBit (markerPR (crossBudgetPR d) w) (markerPR .zero w)
def prefixOK {k:Nat}(s d:PR k):PR k:=
  let f:=one ProperPrefix.frameP s
  let t:=one ProperPrefix.stageP s
  andBit (two SourceLeaf.frameGuard f d)
    (eqIf (SourceLeaf.sourceTag f) (constant 18)
      (ltIf .zero t (ltIf t (constant 5) (fixedMarkers d (one ProperPrefix.endPR s)) .zero) .zero) .zero)
def guardCode {k:Nat}(t s d:PR k):PR k:=
  switch t [
    (0,andBit (two SourceLeaf.frameGuard s d) (fixedMarkers d (one GroundedMP.frameEndPR s))),
    (1,andBit (two NormalizedMP.guardPR s d)
      (ltIf (one MP.modeP s) (constant 3) (fixedMarkers d (one GroundedMP.endPR s)) .zero)),
    (2,one ResourceIdentity.guardPR s),
    (3,prefixOK s d),
    (4,two ProperLoop.sourceGuardPR s d)] .zero

def leafNode {k:Nat}(t s d:PR k):PR k:=
  node (constant 7) (endCode t s) (rankCode t s) (cutCode t d) .zero (pair t s) d .zero .zero
def leafPR:PR 3:=leafNode (.proj 0) (.proj 1) (.proj 2)
def leafM (t s d:M):M:=at3 leafPR t s d
def leafCheckPR:PR 1:=
  let t:=SourceLeaf.familyP
  let s:=SourceLeaf.stateP
  let d:=auxP
  eqIf (leafNode t s d) (.proj 0) (guardCode t s d) .zero

def capCode {k:Nat}(t s d:PR k):PR k:=
  let own:=switch t [
    (0,one SourceLeaf.envMaxPR (one MP.envP s)),
    (1,one SourceLeaf.envMaxPR (one MP.envP (one MP.payloadP s))),
    (2,one ResourceIdentity.capPR s),
    (3,one SourceLeaf.envMaxPR (one MP.envP (one ProperPrefix.frameP s))),
    (4,one Induction.nP s)] .zero
  normMaxPR (crossBudgetPR d) (normMaxPR (one resourceBoundPR (endCode t s)) own)
def leafCapPR:PR 1:=capCode SourceLeaf.familyP SourceLeaf.stateP auxP

def wrapMP {k:Nat}(q d:PR k):PR k:=
  let t:=one MP.modeP q
  let s:=one MP.payloadP q
  eqIf t (constant 3) (leafNode .zero s d)
    (eqIf t (constant 4) (leafNode (constant 2) (NormalizedIdentity.normal s) d)
      (leafNode (constant 1) q d))
def mpChild {k:Nat}(p i d:PR k):PR k:=
  let q:=two GroundedMP.nextPR p i
  SmallPadding.pad (wrapMP q d)
    (one NormalizedMP.Equal.targetCoeffPR p) (two NormalizedMP.Equal.targetTailPR p d)
    (one NormalizedMP.coeffPR q) (SmallRank.triplePR (one NormalizedMP.countPR q))
def wrapInduction {k:Nat}(q d:PR k):PR k:=
  eqIf (one Induction.modeP q) (constant 3)
    (leafNode (constant 2) (NormalizedIdentity.normal (one Induction.payloadP q)) d)
    (leafNode (constant 4) q d)
def inductionChild {k:Nat}(p i d:PR k):PR k:=
  let q:=two Induction.nextPR p i
  let common:=one ProperLoop.commonTailPR p
  eqIf (two ProperLoop.isResourcePR p i) (constant 1)
    (SmallPadding.pad (two ProperLoop.resourcePredPR p i) .zero common .zero (inc (inc (one Induction.nP p))))
    (SmallPadding.pad (wrapInduction q d) .zero common .zero (SmallRank.triplePR (one ResourceRank.countPR q)))
def identityChild {k:Nat}(p i d:PR k):PR k:=
  let q:=two ResourceIdentity.nextPayloadPR p i
  let child:=eqIf (two ResourceIdentity.nextKindPR p i) (constant 1) q (leafNode (constant 2) q d)
  let tg:=one first (two ResourceIdentity.rulePR p i)
  let pad:=SmallPadding.pad child .zero (two ResourceIdentity.commonTailPR p i) .zero (two ResourceIdentity.childTailPR p i)
  eqIf tg (constant 1) pad (eqIf tg (constant 4) pad child)

def frameRule {k:Nat}(s i:PR k):PR k:=
  switch (SourceLeaf.sourceTag s) [
    (0,two NormalizedMP.rulePR (SourceLeaf.mpState s) i),
    (1,two NormalizedGen.rulePR s i),
    (18,two ProperPrefix.rulePR (ProperPrefix.mk .zero s) i)] .zero
def framePred {k:Nat}(s i d:PR k):PR k:=
  switch (SourceLeaf.sourceTag s) [
    (0,mpChild (SourceLeaf.mpState s) i d),
    (1,leafNode .zero (two NormalizedGen.nextPR s i) d),
    (18,leafNode (constant 3) (ProperPrefix.mk (constant 1) s) d)] .zero
def frameReceipt {k:Nat}(s i d:PR k):PR k:=
  switch (SourceLeaf.sourceTag s) [
    (0,two NormalizedMP.Equal.equalStepPR (SourceLeaf.mpState s) d),
    (1,two NormalizedGen.receiptPR s i),
    (18,one ProperPrefix.rootReceiptPR s)] .zero
def rulePR:PR 2:=
  let p:PR 2:=.proj 0
  let i:PR 2:=.proj 1
  let s:=one SourceLeaf.stateP p
  switch (one SourceLeaf.familyP p) [
    (0,frameRule s i),(1,two NormalizedMP.rulePR s i),(2,two ResourceIdentity.properRulePR s i),
    (3,two ProperPrefix.rulePR s i),(4,two ProperLoop.rulePR s i)] .zero
def predPR:PR 2:=
  let p:PR 2:=.proj 0
  let i:PR 2:=.proj 1
  let s:=one SourceLeaf.stateP p
  let d:=one auxP p
  switch (one SourceLeaf.familyP p) [
    (0,framePred s i d),(1,mpChild s i d),(2,identityChild s i d),
    (3,eqIf (one ProperPrefix.stageP s) (constant 4)
        (leafNode (constant 4) (two ProperPrefix.nextLoopPR s i) d)
        (leafNode (constant 3) (one ProperPrefix.nextPrefixPR s) d)),
    (4,inductionChild s i d)] .zero
def receiptPR:PR 2:=
  let p:PR 2:=.proj 0
  let i:PR 2:=.proj 1
  let s:=one SourceLeaf.stateP p
  let d:=one auxP p
  switch (one SourceLeaf.familyP p) [
    (0,frameReceipt s i d),(1,two NormalizedMP.Equal.equalStepPR s d),
    (2,two ResourceIdentity.equalReceiptPR s i),
    (3,eqIf (one ProperPrefix.stageP s) (constant 4)
        (two ProperPrefix.universalReceiptPR s i) (one ProperPrefix.prefixReceiptPR s)),
    (4,one ProperLoop.equalReceiptPR s)] .zero

end PALogic.Spec.PA.Signed.Preproof.UnifiedSource
