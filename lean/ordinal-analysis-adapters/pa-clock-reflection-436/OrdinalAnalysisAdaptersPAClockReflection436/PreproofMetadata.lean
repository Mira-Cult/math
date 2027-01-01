import OrdinalAnalysisAdaptersPAClockReflection436.StepDownConstructors
import OrdinalAnalysisAdaptersPAClockReflection436.SequentResourceBound
import OrdinalAnalysisAdaptersPAClockReflection436.CNFPlusModel
import PALogic.NumericCheck.PACertificateRaw
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
namespace PALogic.Spec.PA.Signed.Preproof
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.Code.BoundedReceiptGuard Aperture.PRA.Packed.BoundedGuard
open Aperture.PRA.LiteralDiagonal.Model
open OrdinalProperties.Goodstein.Coded OrdinalProperties.Goodstein.Model
open BeeperPA.Ordinal.Coding.Model
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.Certificate.NumericalCheck
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable
/-- Numerical preproof metadata. This is not yet the proper-proof
predicate: the finite Hilbert ingress and local Pred/Rule/Step theorem
remain additional requirements. Raw syntax fields and elementary
constructor equations are checked independently here. -/
def tag : PR 1:=first
def payload : PR 1:=second
def endP : PR 1:=one first payload
def tail1 : PR 1:=one second payload
def ordP : PR 1:=one first tail1
def tail2 : PR 1:=one second tail1
def cutP : PR 1:=one first tail2
def tail3 : PR 1:=one second tail2
def accP : PR 1:=one first tail3
def tail4 : PR 1:=one second tail3
def dataP : PR 1:=one first tail4
def tail5 : PR 1:=one second tail4
def auxP : PR 1:=one first tail5
def tail6 : PR 1:=one second tail5
def leftP : PR 1:=one first tail6
def rightP : PR 1:=one second tail6
def node {k:Nat}(tag e o c a d u l r:PR k):PR k:=
  pair tag (pair e (pair o (pair c (pair a (pair d (pair u (pair l r)))))))
def nodeM (tag e o c a d u l r:M):M:=
  pairN tag (pairN e (pairN o (pairN c (pairN a (pairN d (pairN u (pairN l r)))))))
theorem nodeExact {k:Nat}(tag e o c a d u l r:PR k)(v:Fin k→M):
    eval (node tag e o c a d u l r) v=nodeM (eval tag v) (eval e v) (eval o v) (eval c v) (eval a v) (eval d v) (eval u v) (eval l v) (eval r v) := by
  simp [node,nodeM,pairE]
def endM (p:M):M:=at1 endP p
def ordM (p:M):M:=at1 ordP p
def cutM (p:M):M:=at1 cutP p
def accM (p:M):M:=at1 accP p
private theorem atOne (f g:PR 1)(x:M):at1 (one f g) x=at1 f (at1 g x):=by unfold at1;rw [oneE];rfl
private theorem atFirst (a b:M):at1 first (pairN a b)=a:=fstPair _ _
private theorem atSecond (a b:M):at1 second (pairN a b)=b:=sndPair _ _
theorem nodeFields (t e o c a d u l r:M):
    let p:=nodeM t e o c a d u l r
    at1 tag p=t∧endM p=e∧ordM p=o∧cutM p=c∧accM p=a∧at1 dataP p=d∧at1 auxP p=u∧at1 leftP p=l∧at1 rightP p=r := by
  simp only [tag,endM,ordM,cutM,accM,endP,ordP,cutP,accP,dataP,auxP,leftP,rightP,payload,tail1,tail2,tail3,tail4,tail5,tail6,nodeM,atOne,atFirst,atSecond,true_and,and_true]

/-- Transport of sequent annotations by the actual finite constructors.
This use of signed formula height is an explicit syntactic bound, NOT
the exact Σ-level cut rank of Freund's proof system. -/
def signedRankPR {k:Nat}(p:PR k):PR k:=
  ltIf (one first p) (constant 2) (one formHeightPR (one second p)) .zero
def cutEndPR {k:Nat}(A l r:PR k):PR k:=
  two appendPR (two deletePR (one endP l) (one flipPR A)) (two deletePR (one endP r) A)
def incOrdinal {k:Nat}(a:PR k):PR k:=two appendPR a (inc (pair .zero .zero))
def maxCutPR {k:Nat}(A l r:PR k):PR k:=
  normMaxPR (signedRankPR A) (normMaxPR (one cutP l) (one cutP r))
def reduceCutPR {k:Nat}(A l r:PR k):PR k:=
  normMaxPR (one pred (signedRankPR A)) (normMaxPR (one cutP l) (one cutP r))
def accEndPR {k:Nat}(m p:PR k):PR k:=
  chooseZero m (one endP p) (inc (pair (absentPR (one pred m)) (one endP p)))
def omegaOrdinal {k:Nat}(a:PR k):PR k:=inc (pair a .zero)
/-- PR exponent-raising constructor. This is the ordinary E operation of
the infinitary metadata, not a proved cut-elimination transformation. -/
def eliminatePR : PR 1:=
  node (constant 6) (one endP (.proj 0)) (omegaOrdinal (one ordP (.proj 0)))
    (one pred (one cutP (.proj 0))) (constant 1) .zero .zero (.proj 0) .zero
def cutNodePR : PR 3:=
  node (constant 3) (cutEndPR (.proj 0) (.proj 1) (.proj 2)) (incOrdinal (one ordP (.proj 1)))
    (maxCutPR (.proj 0) (.proj 1) (.proj 2)) (normMaxPR (one accP (.proj 1)) (one accP (.proj 2)))
    (.proj 0) .zero (.proj 1) (.proj 2)
def reduceNodePR : PR 3:=
  node (constant 5) (cutEndPR (.proj 0) (.proj 1) (.proj 2)) (two plusPR (one ordP (.proj 1)) (one ordP (.proj 2)))
    (reduceCutPR (.proj 0) (.proj 1) (.proj 2)) (constant 1) (.proj 0) .zero (.proj 1) (.proj 2)
def accNodePR : PR 3:=
  node (constant 2) (accEndPR (.proj 0) (.proj 2)) (one Aperture.PRA.LiteralDiagonal.StepDown.topP (.proj 1))
    (one cutP (.proj 2)) (one accP (.proj 2)) (.proj 0) (.proj 1) (.proj 2) .zero

theorem eliminateFields (p:M):
    let q:=at1 eliminatePR p
    endM q=endM p∧ordM q=consN (ordM p) Z∧cutM q=P (cutM p)∧accM q=O := by
  dsimp only
  have e:at1 eliminatePR p=nodeM (lit 6) (endM p) (consN (ordM p) Z) (P (cutM p)) O Z Z p Z:=by
    unfold eliminatePR at1 omegaOrdinal
    simp only [nodeExact,constE,oneE,Equations.proj,Equations.zero,incE,pairE,predE]
    rfl
  rw [e]
  obtain ⟨_,he,ho,hc,ha,_⟩:=nodeFields (lit 6:M) (endM p) (consN (ordM p) Z) (P (cutM p)) O Z Z p Z
  exact ⟨he,ho,hc,ha⟩
theorem cutFields (A l r:M):
    let q:=at3 cutNodePR A l r
    endM q=appendM (deleteM (flipM A) (endM l)) (deleteM A (endM r))∧
    ordM q=appendM (ordM l) (consN Z Z)∧accM q=normMax (accM l) (accM r) := by
  dsimp only
  have e:at3 cutNodePR A l r=
      nodeM (lit 3) (appendM (deleteM (flipM A) (endM l)) (deleteM A (endM r)))
        (appendM (ordM l) (consN Z Z)) (at3 (maxCutPR (.proj 0) (.proj 1) (.proj 2)) A l r)
        (normMax (accM l) (accM r)) A Z l r := by
    unfold cutNodePR at3 cutEndPR incOrdinal
    simp only [nodeExact,constE,oneE,twoE,Equations.proj,Equations.zero,incE,pairE,normMaxExact]
    rfl
  rw [e]
  obtain ⟨_,he,ho,_,ha,_⟩:=nodeFields (lit 3:M) (appendM (deleteM (flipM A) (endM l)) (deleteM A (endM r))) (appendM (ordM l) (consN Z Z)) (at3 (maxCutPR (.proj 0) (.proj 1) (.proj 2)) A l r) (normMax (accM l) (accM r)) A Z l r
  exact ⟨he,ho,ha⟩
#print axioms eliminateFields
#print axioms cutFields
end PALogic.Spec.PA.Signed.Preproof
