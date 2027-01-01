import OrdinalAnalysisAdaptersPAClockReflection436.PairedProperResource
import OrdinalAnalysisAdaptersPAClockReflection436.GroundedTermSubstitutionIngress
import OrdinalAnalysisAdaptersPAClockReflection436.GroundedMacroEntry
import OrdinalAnalysisAdaptersPAClockReflection436.UnifiedSourceLeafCode
set_option autoImplicit false
set_option warningAsError true
namespace PALogic.Spec.PA.Signed.PairedPrefix
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.PairedIdentity
open PALogic.Spec.PA.Signed.NormalizedIdentity (normal normalM view viewM)
open PALogic.Spec.PA.Signed.Preproof
open PALogic.Spec.PA.Signed.MacroPrefix (lP rP rawL rawR)
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open Aperture.PRA.LiteralDiagonal.Model Aperture.PRA.LiteralDiagonal.StepDown
open Aperture.PRA.LiteralDiagonal.StepDown.SmallRank
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M] {k:Nat}
attribute [local instance] Classical.propDecidable

/-- Actual source frame, before any previously bundled logical
expansion. Stages split each implication into its two unary rules. -/
def mk (stage frame:PR k):PR k:=pair stage frame
def mkM (stage frame:M):M:=pairN stage frame
def stageP :PR 1:=first
def frameP :PR 1:=second
def stage (s:M):M:=F s
def frame (s:M):M:=G s
def tagOf (f:PR k):PR k:=SourceLeaf.sourceTag f
def rootOf (f:PR k):PR k:=groundPR (one second (one MP.formP f)) (one MP.envP f)
def baseOf (f:PR k):PR k:=one GroundedMP.frameEndPR f
def firstNeg (f:PR k):PR k:=negativePR (one lP (rootOf f))
def firstPos (f:PR k):PR k:=positivePR (one rP (rootOf f))
def innerNeg (f:PR k):PR k:=negativePR (one lP (one rP (rootOf f)))
def innerPos (f:PR k):PR k:=positivePR (one rP (one rP (rootOf f)))
def upToFirstLeft (f:PR k):PR k:=Identity.prepend (firstNeg f) (baseOf f)
def upToFirstBoth (f:PR k):PR k:=two Identity.disjExtendPR (rootOf f) (baseOf f)
def upToSecondLeft (f:PR k):PR k:=Identity.prepend (innerNeg f) (upToFirstBoth f)
def upToSecondBoth (f:PR k):PR k:=two Identity.disjExtendPR (one rP (rootOf f)) (upToFirstBoth f)

def pair7PR :PR 1:=groundedAllElimState MP.proofP MP.formP MP.envP MP.sideP
def eq9PR :PR 1:=groundedEqSubstState MP.proofP MP.formP MP.envP MP.sideP
def witness7PR :PR 1:=two termEvalPR (groundedSubTerm MP.proofP MP.envP 1) MP.envP
def pair7 (f:PR k):PR k:=one pair7PR f
def eq9 (f:PR k):PR k:=one eq9PR f
def witness7 (f:PR k):PR k:=one witness7PR f

def endPR :PR 1:=
  let f:=frameP
  UnifiedSource.switch stageP [(0,baseOf f),(1,upToFirstLeft f),(2,upToFirstBoth f),
    (3,upToSecondLeft f),(4,upToSecondBoth f)] .zero

/-- Guard the actual original proof, the bounded prefix stage, and
the specific zero absence required by the resource ladder. -/
def guardPR :PR 2:=
  let s:PR 2:=.proj 0
  let d:PR 2:=.proj 1
  let f:=one frameP s
  let t:=one stageP s
  let tags:=eqIf (tagOf f) (constant 7)
    (ltIf t (constant 3) (constant 1) .zero)
    (eqIf (tagOf f) (constant 9)
      (ltIf t (constant 4) (constant 1)
        (eqIf t (constant 4) (chooseZero (one first (eq9 f)) (constant 1) .zero) .zero)) .zero)
  UnifiedSource.andBit (two SourceLeaf.frameGuard f d)
    (UnifiedSource.andBit tags (two memberPR' (absentPR .zero) (baseOf f)))

/-- The tag7 terminal pair has the original term and its numeral
mate. The tag9 unequal case terminates with the actual negative
equality; no surrogate identity proof is inserted. -/
def pairTail (f:PR k):PR k:=
  let q:=eq9 f
  eqIf (tagOf f) (constant 7)
    (one PairedProper.tailPR (normal (pair7 f)))
    (chooseZero (one first q) (constant 2) (one PairedProper.tailPR (normal (one second q))))

def common (f:PR k):PR k:=
  eqIf (tagOf f) (constant 7) (normMaxPR (pairTail f) (inc (inc (witness7 f)))) (pairTail f)

def tailPR :PR 1:=
  let f:=frameP
  let t:=stageP
  let U:=common f
  add U (sub (constant 4) t)
def rankPR :PR 1:=rankExpr .zero tailPR

def capPR :PR 1:=
  let f:=frameP
  let own:=eqIf (tagOf f) (constant 7) (witness7 f) .zero
  normMaxPR (one resourceBoundPR endPR)
    (normMaxPR (one SourceLeaf.envMaxPR (one MP.envP f)) own)

def rulePR :PR 2:=
  let s:PR 2:=.proj 0
  let j:PR 2:=.proj 1
  let t:=one stageP s
  let f:=one frameP s
  let root:=positivePR (rootOf f)
  let inner:=firstPos f
  let n:=witness7 f
  let allNeg:=firstNeg f
  let branch:=chooseZero j (memberPR n) (one first (one second (two principalPR allNeg n)))
  UnifiedSource.switch t [
    (0,view (constant 2) root .zero (firstNeg f)),
    (1,view (constant 2) root .zero (firstPos f)),
    (2,eqIf (tagOf f) (constant 7) (view (constant 4) allNeg n branch) (view (constant 2) inner .zero (innerNeg f))),
    (3,view (constant 2) inner .zero (innerPos f)),
    (4,view .zero (one first (one second (eq9 f))) .zero .zero)] .zero

def resourcePred (n:PR k):PR k:=two Preproof.resourceReachPR n (one Identity.finiteOrdinalPR (constant 2))

/-- Child-kind 0: another prefix; 1: paired normalized source;
2: original resource ladder. -/
def nextKindPR :PR 2:=
  let s:PR 2:=.proj 0
  let t:=one stageP s
  let f:=one frameP s
  eqIf t (constant 2)
    (eqIf (tagOf f) (constant 7) (chooseZero (.proj 1) (constant 2) (constant 1)) .zero)
    (eqIf t (constant 3) (chooseZero (one first (eq9 f)) .zero (constant 1)) .zero)

def nextPayloadPR :PR 2:=
  let s:PR 2:=.proj 0
  let t:=one stageP s
  let f:=one frameP s
  UnifiedSource.switch nextKindPR [
    (0,mk (inc t) f),
    (1,normal (eqIf (tagOf f) (constant 7) (pair7 f) (one second (eq9 f)))),
    (2,resourcePred (witness7 f))] .zero

def childTailPR :PR 2:=
  UnifiedSource.switch nextKindPR [
    (0,one tailPR nextPayloadPR),(1,one PairedProper.tailPR nextPayloadPR),
    (2,inc (inc (witness7 (one frameP (.proj 0)))))] .zero
def targetTailPR :PR 2:=
  eqIf (one first rulePR) (constant 4) (common (one frameP (.proj 0)))
    (eqIf (one stageP (.proj 0)) (constant 3) (common (one frameP (.proj 0))) childTailPR)
def receiptPR :PR 2:=one identityPR (one rankPR (.proj 0))

def endM (s:M):M:=at1 endPR s
def tail (s:M):M:=at1 tailPR s
def rankM (s:M):M:=at1 rankPR s
def cap (s:M):M:=at1 capPR s
def ruleM (s i:M):M:=at2 rulePR s i
def nextKind (s i:M):M:=at2 nextKindPR s i
def nextPayload (s i:M):M:=at2 nextPayloadPR s i
def childTail (s i:M):M:=at2 childTailPR s i
def targetTail (s i:M):M:=at2 targetTailPR s i
def receiptM (s i:M):M:=at2 receiptPR s i

end PALogic.Spec.PA.Signed.PairedPrefix
