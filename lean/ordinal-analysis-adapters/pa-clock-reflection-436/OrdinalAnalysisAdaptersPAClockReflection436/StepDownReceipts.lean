import OrdinalAnalysisAdaptersPAClockReflection436.CNFFundDomination
import PRALogic.ModelAutomation.ReceiptGuardLocal
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
namespace Aperture.PRA.LiteralDiagonal.StepDown
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.Packed.BoundedGuard Aperture.Code.BoundedReceiptGuard
open Aperture.PRA.LiteralDiagonal.Model
open BeeperPA.Ordinal.Coding BeeperPA.Ordinal.Coding.Model
open OrdinalProperties.Goodstein.Coded OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

/-- Finite numeric step-down syntax. All fields are literal paired
natural codes. Top and bottom are actual raw CNF codes; base is the
maximum fundamental-sequence parameter. The prefix constructor uses
literal CNF concatenation, with both endpoints required legal. -/
def tagP : PR 1:=first
def fields : PR 1:=second
def topP : PR 1:=one first fields
def bottomP : PR 1:=one first (one second fields)
def baseP : PR 1:=one first (one second (one second fields))
def argP : PR 1:=one first (one second (one second (one second fields)))
def leftP : PR 1:=one first (one second (one second (one second (one second fields))))
def rightP : PR 1:=one second (one second (one second (one second (one second fields))))
def tagM (p:M):M:=at1 tagP p
def topM (p:M):M:=at1 topP p
def bottomM (p:M):M:=at1 bottomP p
def baseM (p:M):M:=at1 baseP p
def argM (p:M):M:=at1 argP p
def leftM (p:M):M:=at1 leftP p
def rightM (p:M):M:=at1 rightP p
def nodeM (tag top bot base arg l r:M):M :=
  pairN tag (pairN top (pairN bot (pairN base (pairN arg (pairN l r)))))
private theorem firstPush (x:M):eval first (push x Fin.elim0)=F x:=rfl
private theorem secondPush (x:M):eval second (push x Fin.elim0)=G x:=rfl
theorem nodeFields (tag top bot base arg l r:M):
    let c:=nodeM tag top bot base arg l r
    tagM c=tag∧topM c=top∧bottomM c=bot∧baseM c=base∧argM c=arg∧leftM c=l∧rightM c=r := by
  unfold tagM topM bottomM baseM argM leftM rightM tagP topP bottomP baseP argP leftP rightP fields nodeM at1
  simp only [oneE,Equations.proj,fE,gE,firstPush,secondPush,fstPair,sndPair,true_and,and_true]

/-- Local row checks are finite, with actual prior table references.
Tags 0/1/2/3 are Fund/Compose/Prefix/Omega. -/
def goodCNF (p:PR 1):BoundedReceiptGuard:=.equal (one validCode p) (constant 1)
def fundP (a n:PR 1):PR 1:=one second (two dataPR a n)
def omegaP (a:PR 1):PR 1:=inc (pair a .zero)
def fundG :BoundedReceiptGuard:=
  .both (.equal tagP .zero) (.equal bottomP (fundP topP baseP))
def composeG :BoundedReceiptGuard:=
  .both (.equal tagP (constant 1)) (.both (.prior leftP) (.both (.prior rightP)
    (.both (.equal topP (one topP leftP)) (.both (.equal bottomP (one bottomP rightP))
      (.both (.equal (one bottomP leftP) (one topP rightP))
        (.equal baseP (normMaxPR (one baseP leftP) (one baseP rightP))))))))
def prefixG :BoundedReceiptGuard:=
  .both (.equal tagP (constant 2)) (.both (.prior leftP) (.both
    (.equal topP (two appendPR argP (one topP leftP)))
    (.both (.equal bottomP (two appendPR argP (one bottomP leftP)))
      (.equal baseP (one baseP leftP)))))
def omegaG :BoundedReceiptGuard:=
  .both (.equal tagP (constant 3)) (.both (.prior leftP) (.both
    (.equal topP (omegaP (one topP leftP)))
    (.both (.equal bottomP (omegaP (one bottomP leftP)))
      (.equal baseP (one baseP leftP)))))
def stepGuard :BoundedReceiptGuard:=
  .both (goodCNF topP) (.both (goodCNF bottomP) (.either fundG (.either composeG (.either prefixG omegaG))))
def stepAcceptPR : PR 1:=stepGuard.accepts
def stepAccept (p:M):Prop:=at1 stepAcceptPR p=O

theorem stepLocal (p:M):stepAccept p ↔
    validM (topM p)=O∧validM (bottomM p)=O∧
    ((tagM p=Z∧bottomM p=fundM (topM p) (baseM p))∨
     (tagM p=O∧(leftM p<ₚp∧stepAccept (leftM p))∧(rightM p<ₚp∧stepAccept (rightM p))∧
       topM p=topM (leftM p)∧bottomM p=bottomM (rightM p)∧bottomM (leftM p)=topM (rightM p)∧
       baseM p=normMax (baseM (leftM p)) (baseM (rightM p)))∨
     (tagM p=lit 2∧(leftM p<ₚp∧stepAccept (leftM p))∧topM p=appendM (argM p) (topM (leftM p))∧
       bottomM p=appendM (argM p) (bottomM (leftM p))∧baseM p=baseM (leftM p))∨
     (tagM p=lit 3∧(leftM p<ₚp∧stepAccept (leftM p))∧topM p=consN (topM (leftM p)) Z∧
       bottomM p=consN (bottomM (leftM p)) Z∧baseM p=baseM (leftM p))) := by
  change accepted stepGuard p=O↔_
  rw [acceptsLocalModel]
  simp only [stepGuard,goodCNF,fundG,composeG,prefixG,omegaG,holdsM]
  unfold at1
  simp only [oneE,twoE,Equations.proj,constE,Equations.zero,fE,gE,normMaxExact,fundP,omegaP,incE,pairE]
  rfl
#print axioms stepLocal
end Aperture.PRA.LiteralDiagonal.StepDown
