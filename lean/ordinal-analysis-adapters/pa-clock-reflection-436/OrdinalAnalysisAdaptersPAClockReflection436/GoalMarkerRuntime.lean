import OrdinalAnalysisAdaptersPAClockReflection436.GoalMarkerABI
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
namespace PALogic.Spec.PA.Signed.FalsePlan
open PALogic.Spec.PA PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.NumericSyntax.SigmaReceipt PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

private theorem litNe (a b:Nat)(h:a≠b):(lit a:M)≠lit b:=fun e=>h (litInjective _ _ e)
private theorem literalDispatch (m:M):
    at1 goalMarkLiteralPR m=
      if F m=lit 0 then at1 (entryLiteral 0) (G m) else
      if F m=lit 1 then at1 (entryLiteral 1) (G m) else
      if F m=lit 2 then at1 (entryLiteral 2) (G m) else
      if F m=lit 3 then at1 (entryLiteral 3) (G m) else
      if F m=lit 4 then at1 (markLiteralPR goalRows) (G m) else Z:=by
  unfold goalMarkLiteralPR at1
  simp only [eqIfE',constE,oneE,Equations.zero]
  rfl
theorem literalEntry0 (f n z:M):at1 goalMarkLiteralPR (entryMark 0 f n z)=goalStart f:=by
  rw [literalDispatch];unfold entryMark;rw [fstPair,sndPair,ite_eq_left rfl,entryLiteral0]
theorem literalEntry1 (f n z:M):at1 goalMarkLiteralPR (entryMark 1 f n z)=goalAfterN f n:=by
  rw [literalDispatch];unfold entryMark;rw [fstPair,sndPair,ite_eq_right (litNe 1 0 (by decide)),ite_eq_left rfl,entryLiteral1]
theorem literalEntry2 (f n z:M):at1 goalMarkLiteralPR (entryMark 2 f n z)=goalBeforeZ f n:=by
  rw [literalDispatch];unfold entryMark;rw [fstPair,sndPair,ite_eq_right (litNe 2 0 (by decide)),ite_eq_right (litNe 2 1 (by decide)),ite_eq_left rfl,entryLiteral2]
theorem literalEntry3 (f n z:M):at1 goalMarkLiteralPR (entryMark 3 f n z)=goalAfterZ f n z:=by
  rw [literalDispatch];unfold entryMark;rw [fstPair,sndPair,ite_eq_right (litNe 3 0 (by decide)),ite_eq_right (litNe 3 1 (by decide)),ite_eq_right (litNe 3 2 (by decide)),ite_eq_left rfl,entryLiteral3]
theorem literalGraphMark (m:M):at1 goalMarkLiteralPR (graphMark m)=at1 (markLiteralPR goalRows) m:=by
  rw [literalDispatch];unfold graphMark;rw [fstPair,sndPair,ite_eq_right (litNe 4 0 (by decide)),ite_eq_right (litNe 4 1 (by decide)),ite_eq_right (litNe 4 2 (by decide)),ite_eq_right (litNe 4 3 (by decide)),ite_eq_left rfl]
/-- Source rule numbers for the four unresolved root phases and the
ordinary graph-falsity runtime. -/
def goalMarkKindPR : PR 1:=
  eqIf first (constant 0) (constant 3)
    (eqIf first (constant 1) (constant 5)
      (eqIf first (constant 2) (constant 4)
        (eqIf first (constant 3) (constant 5)
          (eqIf first (constant 4) (one (markKindPR goalRows) second) .zero))))
def goalMarkChoicePR : PR 1:=
  eqIf first (constant 0) (one entryN second)
    (eqIf first (constant 4) (one (markChoicePR goalRows) second) .zero)
def goalReceiptTestPR :PR 1:=.comp goalGraphPR (Fin.cases entryZ (Fin.cases entryN (fun _=>entryF)))
theorem goalReceiptTestExact (f n z:M):at1 goalReceiptTestPR (entryData f n z)=at3 verifyPR f (packTwoM n (F z)) (G z):=by
  unfold goalReceiptTestPR at1
  rw [Equations.comp]
  have eq:(fun i:Fin 3=>eval (Fin.cases entryZ (Fin.cases entryN (fun _=>entryF)) i) (push (entryData f n z) Fin.elim0))=
      fun i=>val (goalArgs i) (goalEnv f n z):=by
    rw [goalArgsExact]
    funext i
    refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun k=>Fin.cases ?_ (fun l=>l.elim0) k) j) i <;>
      simp only [Fin.cases_zero,Fin.cases_succ]
    · exact (entryFields f n z).2.2
    · exact (entryFields f n z).2.1
    · exact (entryFields f n z).1
  rw [eq,goalEval]

/-- When the existential branch supplies z, success is reported at once.
Otherwise the exact fixed graph marker can continue falsifying the
literal original receipt graph. -/
def goalMarkSuccessPR : PR 1:=
  eqIf first (constant 3) (eqIf (one goalReceiptTestPR second) (constant 1) (constant 1) .zero) .zero

def goalMarkNextPR : PR 2:=
  let m:=PR.proj (0:Fin 2)
  let i:=PR.proj (1:Fin 2)
  let tag:=one first m
  let d:=one second m
  let f:=one entryF d
  let n:=one entryN d
  eqIf tag (constant 0) (pair (constant 1) d)
    (eqIf tag (constant 1) (pair (constant 2) d)
      (eqIf tag (constant 2) (pair (constant 3) (entryDataPR f n i))
        (eqIf tag (constant 3) (pair (constant 4) (pair .zero (entryEnvZPR f n (one entryZ d))))
          (eqIf tag (constant 4) (pair (constant 4) (two (markNextPR goalRows) d i)) .zero))))
theorem nextDispatch (m i:M):
    at2 goalMarkNextPR m i=
    if F m=lit 0 then pairN (lit 1) (G m) else
    if F m=lit 1 then pairN (lit 2) (G m) else
    if F m=lit 2 then pairN (lit 3) (entryData (at1 entryF (G m)) (at1 entryN (G m)) i) else
    if F m=lit 3 then graphMark (pairN Z (goalEnv (at1 entryF (G m)) (at1 entryN (G m)) (at1 entryZ (G m)))) else
    if F m=lit 4 then graphMark (at2 (markNextPR goalRows) (G m) i) else Z:=by
  unfold goalMarkNextPR at2 entryDataPR graphMark entryData
  simp only [eqIfE',constE,pairE,entryEnvZExact,Equations.zero,oneE,twoE,Equations.proj]
  rfl
theorem successDispatch (m:M):at1 goalMarkSuccessPR m=O↔F m=lit 3∧at1 goalReceiptTestPR (G m)=O:=by
  unfold goalMarkSuccessPR at1
  simp only [eqIfE',constE,oneE,Equations.zero]
  change (if F m=lit 3 then if at1 goalReceiptTestPR (G m)=O then O else Z else Z)=O↔_
  split <;> simp_all [show (Z:M)≠O from fun h=>Equations.nz _ h.symm] <;> rfl
theorem successEntry (f n z:M):
    at1 goalMarkSuccessPR (entryMark 3 f n z)=O↔at3 verifyPR f (packTwoM n (F z)) (G z)=O:=by
  rw [successDispatch];unfold entryMark;rw [fstPair,sndPair,goalReceiptTestExact];simp
theorem nextEntry0 (f n z i:M):at2 goalMarkNextPR (entryMark 0 f n z) i=entryMark 1 f n z:=by
  rw [nextDispatch];unfold entryMark;rw [fstPair,sndPair,ite_eq_left rfl]
theorem nextEntry1 (f n z i:M):at2 goalMarkNextPR (entryMark 1 f n z) i=entryMark 2 f n z:=by
  rw [nextDispatch];unfold entryMark;rw [fstPair,sndPair,ite_eq_right (litNe 1 0 (by decide)),ite_eq_left rfl]
theorem nextEntry2 (f n z i:M):at2 goalMarkNextPR (entryMark 2 f n z) i=entryMark 3 f n i:=by
  rw [nextDispatch];unfold entryMark;rw [fstPair,sndPair,ite_eq_right (litNe 2 0 (by decide)),ite_eq_right (litNe 2 1 (by decide)),ite_eq_left rfl,(entryFields f n z).1,(entryFields f n z).2.1]
theorem nextEntry3 (f n z i:M):at2 goalMarkNextPR (entryMark 3 f n z) i=graphMark (mark (row goalPlan 0) (goalEnv f n z)):=by
  rw [nextDispatch];unfold entryMark;rw [fstPair,sndPair,ite_eq_right (litNe 3 0 (by decide)),ite_eq_right (litNe 3 1 (by decide)),ite_eq_right (litNe 3 2 (by decide)),ite_eq_left rfl,(entryFields f n z).1,(entryFields f n z).2.1,(entryFields f n z).2.2]
  rfl
theorem nextGraphMark (m i:M):at2 goalMarkNextPR (graphMark m) i=graphMark (at2 (markNextPR goalRows) m i):=by
  rw [nextDispatch];unfold graphMark;rw [fstPair,sndPair,ite_eq_right (litNe 4 0 (by decide)),ite_eq_right (litNe 4 1 (by decide)),ite_eq_right (litNe 4 2 (by decide)),ite_eq_right (litNe 4 3 (by decide)),ite_eq_left rfl]
theorem entry3Continue (f n z i:M)(h:at1 goalMarkSuccessPR (entryMark 3 f n z)≠O):
    at1 (markGuardPR goalRows) (G (at2 goalMarkNextPR (entryMark 3 f n z) i))=O∧
    childOf (at1 goalMarkLiteralPR (entryMark 3 f n z)) i=at1 goalMarkLiteralPR (at2 goalMarkNextPR (entryMark 3 f n z) i):=by
  rw [nextEntry3,literalEntry3,literalGraphMark,goalMarkerLiteral]
  unfold graphMark;rw [sndPair]
  exact ⟨goalMarkerGuard _ _ _ (fun e=>h ((successEntry _ _ _).mpr e)),goalFinishExact _ _ _ _⟩
#print axioms successEntry
#print axioms entry3Continue
#print axioms literalEntry0
#print axioms literalGraphMark
#print axioms goalReceiptTestExact
end PALogic.Spec.PA.Signed.FalsePlan
