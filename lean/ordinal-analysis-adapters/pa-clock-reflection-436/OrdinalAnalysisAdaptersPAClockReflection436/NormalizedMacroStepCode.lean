import OrdinalAnalysisAdaptersPAClockReflection436.NormalizedMacroCode
import OrdinalAnalysisAdaptersPAClockReflection436.ResourceIdentityValidity
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.NormalizedMacro
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.Packed.Parametric
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Identity
open PALogic.Spec.PA.Signed.MacroPrefix
open PALogic.Spec.PA.Signed.MacroPrefix.RawFamily
open BeeperPA.Ordinal.Coding.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M] {k:Nat}
attribute [local instance] Classical.propDecidable

/-- Finish an actual raw transition. Tag 0 is another normalized macro;
tag 1 is a resource-aware normalized identity state. The actual roster
is retained in either branch. Tag 2 is reserved for a proper resource axiom. -/
def finish (z r:PR k):PR k:=
  chooseZero (one first z)
    (pair .zero (normal (one second z) r))
    (pair (constant 1) (NormalizedIdentity.normal (attachRosterPR (one second z) r)))
noncomputable def finishM (z r:M):M:=if F z=Z then pairN Z (normalM (G z) r)
  else pairN O (NormalizedIdentity.normalM (attachRoster (G z) r))
theorem finishRead (z r:PR k)(v:Fin k→M):eval (finish z r) v=finishM (eval z v) (eval r v):=by
  unfold finish finishM
  simp only [chooseE,oneE,fE,gE,normalRead,pairE,constE,Equations.zero,NormalizedIdentity.normal,attachRead]
  by_cases h:F (eval z v)=Z <;> simp [h,condZ,condNZ,NormalizedIdentity.normalM,show (lit 1:M)=O from rfl]

def stepPR (f:RawFamily):PR 2:=
  let s:PR 2:=.proj 0
  let i:PR 2:=.proj 1
  let p:=one originalP s
  let r:=one rosterP s
  let j:=one replyP s
  let t:=one first (two f.rule p i)
  let regular:=finish (two f.step p i) (three (f.updateRosterPR) p i r)
  chooseZero (one modeP s)
    (eqIf t (constant 8) (pair .zero (pending p r i))
      (eqIf t (constant 4) (chooseZero i (pair (constant 2) (ResourceIdentity.resourceLeafPR (two f.witness p i))) regular) regular))
    (finish (two f.step p j) r)
def advance (f:RawFamily)(s i:M):M:=at2 (stepPR f) s i

theorem advanceNormal (f:RawFamily)(p r i:M):advance f (normalM p r) i=
  if f.tagM p i=lit 8 then pairN Z (pendingM p r i) else
  if f.tagM p i=lit 4∧i=Z then pairN (lit 2) (ResourceIdentity.resourceLeaf (f.witnessM p i)) else
  finishM (f.stepM p i) (f.updateRoster p i r):=by
  unfold advance stepPR at2
  rw [chooseE,oneE,Equations.proj]
  change cond (mode (normalM p r)) _ _=_
  rw [(normalFields p r).1,condZ]
  simp only [eqIfE',oneE,twoE,fE,constE,pairE,Equations.zero,Equations.proj,chooseE,pendingRead,finishRead,threeEActual,ResourceIdentity.resourceLeafExact]
  change (if f.tagM (original (normalM p r)) i=lit 8 then pairN Z (pendingM (original (normalM p r)) (roster (normalM p r)) i) else
    if f.tagM (original (normalM p r)) i=lit 4 then cond i (pairN (lit 2) (ResourceIdentity.resourceLeaf (f.witnessM (original (normalM p r)) i)))
      (finishM (f.stepM (original (normalM p r)) i) (at3 f.updateRosterPR (original (normalM p r)) i (roster (normalM p r))))
    else finishM (f.stepM (original (normalM p r)) i) (at3 f.updateRosterPR (original (normalM p r)) i (roster (normalM p r))))=_
  rw [(normalFields p r).2.1,(normalFields p r).2.2.1,f.updateRead]
  by_cases d:f.tagM p i=lit 8 <;> by_cases e:f.tagM p i=lit 4 <;> by_cases z:i=Z <;> simp [d,e,z,condZ,condNZ]

theorem advancePending (f:RawFamily)(p r i j:M):advance f (pendingM p r i) j=finishM (f.stepM p i) r:=by
  unfold advance stepPR at2
  rw [chooseE,oneE,Equations.proj]
  change cond (mode (pendingM p r i)) _ _=_
  rw [(pendingFields p r i).1,condNZ (show (O:M)≠Z from Equations.nz _)]
  simp only [finishRead,oneE,twoE,Equations.proj]
  change finishM (f.stepM (original (pendingM p r i)) (reply (pendingM p r i))) (roster (pendingM p r i))=_
  rw [(pendingFields p r i).2.1,(pendingFields p r i).2.2.1,(pendingFields p r i).2.2.2]

/-- Disjunction is split into two unary introductions; the selected
resource branch of a negative universal prints the original member
literal. The pending right formula is recovered from the actual
principal operation on the original raw formula. -/
def rulePR (f:RawFamily):PR 2:=
  let s:PR 2:=.proj 0
  let i:PR 2:=.proj 1
  let p:=one originalP s
  let r:=two f.rule p i
  let t:=one first r
  let j:=one replyP s
  let a:=one f.principal p
  let n:=two f.witness p i
  let n' :=two f.witness p j
  let v:=two PALogic.Spec.PA.Signed.principalPR a n'
  chooseZero (one modeP s)
    (eqIf t (constant 8) (NormalizedIdentity.view (constant 2) a .zero (one second (one second (one second r))))
      (eqIf t (constant 4) (chooseZero i (NormalizedIdentity.view (constant 4) a n (memberPR n)) r) r))
    (NormalizedIdentity.view (constant 2) a (constant 1) (rhsView v))
def ruleM (f:RawFamily)(s i:M):M:=at2 (rulePR f) s i
theorem ruleNormal (f:RawFamily)(p r i:M):ruleM f (normalM p r) i=
    if f.tagM p i=lit 8 then NormalizedIdentity.viewM (lit 2) (f.principalM p) Z (G (G (G (f.ruleM p i)))) else
    if f.tagM p i=lit 4∧i=Z then NormalizedIdentity.viewM (lit 4) (f.principalM p) (f.witnessM p i) (pairN (lit 2) (f.witnessM p i)) else f.ruleM p i:=by
  unfold ruleM rulePR at2
  rw [chooseE,oneE,Equations.proj]
  change cond (mode (normalM p r)) _ _=_
  rw [(normalFields p r).1,condZ]
  simp only [eqIfE',oneE,twoE,fE,gE,constE,pairE,Equations.proj,chooseE,NormalizedIdentity.view,memberPR,Equations.zero]
  change (if f.tagM (original (normalM p r)) i=lit 8 then NormalizedIdentity.viewM (lit 2) (f.principalM (original (normalM p r))) Z (G (G (G (f.ruleM (original (normalM p r)) i)))) else
    if f.tagM (original (normalM p r)) i=lit 4 then cond i (NormalizedIdentity.viewM (lit 4) (f.principalM (original (normalM p r))) (f.witnessM (original (normalM p r)) i) (pairN (lit 2) (f.witnessM (original (normalM p r)) i))) (f.ruleM (original (normalM p r)) i)
    else f.ruleM (original (normalM p r)) i)=_
  rw [(normalFields p r).2.1]
  by_cases d:f.tagM p i=lit 8 <;> by_cases e:f.tagM p i=lit 4 <;> by_cases z:i=Z <;> simp [d,e,z,condZ,condNZ]

theorem rulePending (f:RawFamily)(p r i j:M):ruleM f (pendingM p r i) j=
    NormalizedIdentity.viewM (lit 2) (f.principalM p) O
      (G (G (PALogic.Spec.PA.Signed.principalM (f.principalM p) (f.witnessM p i)))):=by
  unfold ruleM rulePR at2
  rw [chooseE,oneE,Equations.proj]
  change cond (mode (pendingM p r i)) _ _=_
  rw [(pendingFields p r i).1,condNZ (show (O:M)≠Z from Equations.nz _)]
  simp only [NormalizedIdentity.view,pairE,constE,oneE,twoE,Equations.proj,rhsView,gE]
  change NormalizedIdentity.viewM (lit 2) (f.principalM (original (pendingM p r i))) O
    (G (G (PALogic.Spec.PA.Signed.principalM (f.principalM (original (pendingM p r i))) (f.witnessM (original (pendingM p r i)) (reply (pendingM p r i))))))=_
  rw [(pendingFields p r i).2.1,(pendingFields p r i).2.2.2]
#print axioms advanceNormal
#print axioms rulePending
end PALogic.Spec.PA.Signed.NormalizedMacro
