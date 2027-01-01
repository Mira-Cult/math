import OrdinalAnalysisAdaptersPAClockReflection436.DynamicReceiptReach
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace Aperture.PRA.LiteralDiagonal.StepDown.Dynamic
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.Packed.Rows Aperture.PRA.Packed.Course
open Aperture.PRA.LiteralDiagonal.Model
open Aperture.PRA.LiteralDiagonal.Model.DynamicFund
open Aperture.PRA.LiteralDiagonal.StepDown
open BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

/-- Actual original Hardy stack run, read as a supplied finite schedule.
Every live step uses precisely the current numerical stack value;
only an already terminal stack gives a stutter instruction. -/
def stateInstructionPR :PR 1:=chooseZero first .zero (inc second)
def stateInstruction (s:M):M:=at1 stateInstructionPR s
theorem stateInstructionExact (s:M):stateInstruction s=if F s=Z then Z else S (G s):=by
  unfold stateInstruction stateInstructionPR at1
  simp only [chooseE,fE,gE,Equations.proj,incE,Equations.zero]
  change cond (F s) Z (S (G s))=_
  by_cases h:F s=Z
  · rw [h,condZ,ite_eq_left rfl]
  · rw [condNZ h,ite_eq_right h]
def schedulePR :PR 2:=.recN .zero
  (two appendPR (.proj 0) (inc (pair (one stateInstructionPR (two runStatePR (.proj 1) (.proj 2))) .zero)))
def schedule (t s:M):M:=at2 schedulePR t s
theorem scheduleZero (s:M):schedule Z s=Z:=by unfold schedule at2 schedulePR;rw [Equations.recZ,Equations.zero]
theorem scheduleSucc (t s:M):schedule (S t) s=snoc (schedule t s) (stateInstruction (runState t s)):=by
  unfold schedule at2 schedulePR snoc
  simp only [Equations.recS,twoE,incE,pairE,oneE,Equations.proj,Equations.zero]
  rfl
theorem scheduleWidth (t s:M):width (schedule t s)=t:=by
  apply Model.induction (fun t=>width (schedule t s)=t) (by unfold schedule width;pra_matrix)
  · rw [scheduleZero,widthNil]
  · intro i ih;rw [scheduleSucc,widthSnoc,ih]
theorem scheduleSlot (t i s:M)(h:i<ₚt):slot i (schedule t s)=stateInstruction (runState i s):=by
  apply Model.induction (fun t=>i<ₚt→slot i (schedule t s)=stateInstruction (runState i s)) (by unfold schedule slot drop stateInstruction runState;pra_matrix) ?_ ?_ t h
  · intro h;exact False.elim (noSuccZ _ h)
  · intro j ih h
    rw [scheduleSucc]
    rcases ltOrEq (lePred h) with lt|eq
    · have hh:i<ₚwidth (schedule j s):=by rw [scheduleWidth];exact lt
      rw [slotSnocBefore _ _ _ hh,ih lt]
    · rw [eq]
      have hh:=slotSnocLast (schedule j s) (stateInstruction (runState j s))
      rw [scheduleWidth] at hh;exact hh
theorem scheduleRank (t s:M):iter t (rankM s) (schedule t s)=rankM (runState t s):=by
  apply Model.induction (fun t=>iter t (rankM s) (schedule t s)=rankM (runState t s)) (by unfold iter schedule rankM runState;pra_matrix)
  · rw [iterZero,runStateZero]
  · intro j ih
    rw [scheduleSucc]
    have hh:=iterSnoc (schedule j s) (stateInstruction (runState j s)) (rankM s)
    rw [scheduleWidth] at hh
    rw [hh,ih,runStateSucc,stateInstructionExact]
    by_cases z:F (runState j s)=Z
    · rw [ite_eq_left z,moveEmptyModel _ z,actExact,ite_eq_left rfl]
    · rw [ite_eq_right z,actExact,ite_eq_right (Equations.nz _),predS,hardyRankStep _ z]
theorem schedulePrefix (t i s:M)(hi:i≤ₚt):iter i (rankM s) (schedule t s)=rankM (runState i s):=by
  rw [iterAgree i (rankM s) (schedule t s) (schedule i s) (fun j hj=>by rw [scheduleSlot _ _ _ (leTrans hj hi),scheduleSlot _ _ _ hj]),scheduleRank]
theorem valueGe (t s:M):G s≤ₚG (runState t s):=by
  apply Model.induction (fun t=>G s≤ₚG (runState t s)) (by unfold runState LEq;pra_matrix)
  · rw [runStateZero];exact leR _
  · intro j ih
    rw [runStateSucc]
    by_cases z:F (runState j s)=Z
    · rw [moveEmptyModel _ z];exact ih
    · rw [hardyValueStep _ z]
      split
      · exact ih
      · exact leTrans ih (leStep _)
theorem scheduleBase (t s m:M)(h:m≤ₚG s):BaseOK t (schedule t s) m := by
  intro i hi
  rw [scheduleSlot _ _ _ hi,stateInstructionExact]
  split
  · exact .inl rfl
  · exact .inr (by rw [predS];exact leTrans h (valueGe _ _))
theorem scheduleTerminal (t s:M)(h:F (runState t s)=Z):iter t (rankM s) (schedule t s)=Z:=by
  rw [scheduleRank,rankExact,h,reverseZero]

/-- Bounded literal receipt selector for the original stack run. -/
def stackHitPR :PR 3:=
  let t:=PR.proj (0:Fin 3)
  let s:=PR.proj (1:Fin 3)
  let p:=PR.proj (2:Fin 3)
  two (selectWithin DynamicFund.hitTest) t (pair (one topP p) (pair (two schedulePR t s) (one bottomP p)))
def stackHit (t s p:M):M:=at3 stackHitPR t s p
theorem stackHitExact (t s p:M):stackHit t s p=DynamicFund.hitWithin t (topM p) (schedule t s) (bottomM p):=by
  unfold stackHit stackHitPR at3 DynamicFund.hitWithin DynamicFund.key
  simp only [twoE,oneE,pairE,Equations.proj]
  rfl
theorem stackReceiptReach (t s p:M)(hp:stepAccept p)(top:topM p=rankM s)(base:baseM p≤ₚG s)(term:F (runState t s)=Z):
    stackHit t s p≤ₚt∧rankM (runState (stackHit t s p) s)=bottomM p := by
  have h:=receiptReach p t (schedule t s) hp (by rw [scheduleWidth];exact leR _) (scheduleBase _ _ _ base) (by rw [top];exact scheduleTerminal _ _ term)
  dsimp only at h
  rw [←stackHitExact] at h
  exact ⟨h.1,by rw [←schedulePrefix t _ _ h.1,←top];exact h.2⟩

private theorem appendOneNZ (a:M):appendM a (consN Z Z)≠Z:=by
  by_cases z:a=Z
  · rw [z,appendZero];exact Equations.nz _
  · exact appendNonempty _ _ z

/-- A successor rank is literally one paid numerical tick. -/
theorem successorTick (s a:M)(r:rankM s=appendM a (consN Z Z)):
    rankM (at1 movePR s)=a∧G (at1 movePR s)=S (G s):=by
  have nz:rankM s≠Z:=by
    rw [r];exact appendOneNZ _
  have live:=rankNonzeroToStack _ nz
  have one:succM (consN Z Z) (G s)=O:=by unfold succM;rw [dataCons,ite_eq_left rfl,ite_eq_left rfl,fstPair]
  constructor
  · rw [hardyRankStep _ live,r,fundAppend a (consN Z Z) (G s) (show consN (Z:M) Z≠Z from Equations.nz _),fundOneParam,appendRightZero]
  · rw [hardyValueStep _ live,r,succAppend a (consN Z Z) (G s) (show consN (Z:M) Z≠Z from Equations.nz _),one,ite_eq_right (show (O:M)≠Z from Equations.nz _)]
/-- The target of a proper step receipt at successor(child-rank)
is hit and paid within the very same supplied *original* terminal
stack trace. This gives a strict numeric budget increase and an
exact state with child rank, with no fixed-base termination inference. -/
theorem stackReceiptPaid (t s p a:M)(hp:stepAccept p)
    (top:topM p=rankM s)(base:baseM p≤ₚG s)(bottom:bottomM p=appendM a (consN Z Z))
    (term:F (runState t s)=Z):
    let i:=stackHit t s p
    S i≤ₚt∧rankM (runState (S i) s)=a∧
      G (runState (S i) s)=S (G (runState i s))∧G s<ₚG (runState (S i) s) := by
  dsimp only
  have h:=stackReceiptReach t s p hp top base term
  have eq:rankM (runState (stackHit t s p) s)=appendM a (consN Z Z):=h.2.trans bottom
  have live:rankM (runState (stackHit t s p) s)≠Z:=by rw [eq];exact appendOneNZ _
  have lt:stackHit t s p<ₚt:=by
    rcases ltOrEq h.1 with l|e
    · exact l
    · rw [e,rankExact,term,reverseZero] at live
      exact False.elim (live rfl)
  have tick:=successorTick _ _ eq
  rw [←runStateSucc] at tick
  exact ⟨lt,tick.1,tick.2,by rw [tick.2];exact leSucc (valueGe _ _)⟩
#print axioms scheduleRank
#print axioms stackReceiptReach
#print axioms stackReceiptPaid
end Aperture.PRA.LiteralDiagonal.StepDown.Dynamic
