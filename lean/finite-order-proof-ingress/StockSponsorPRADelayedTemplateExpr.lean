import StockSponsorPRADelayedPA

/-!
**Search terms** · shifted template | slot substitution | fresh level | expression coding
-/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.PRA.Delayed
open Aperture.Bridge (PR)
open Aperture.Code (one two inc pair)
open Aperture.PRA
open Aperture.PRA.StockWordFields (push_model tail_model)
open Aperture.PRA.StockPairRaw (cons_eta)
open StockD4CodeHeader (frame instr plan mk okPR and_eval eq_eval)
open StockD4CodeBasic (header sel f p)
open StockD4CodeSigned (vals fields sel_eval)
open StockD4CodeMux (mux chosen select)
open StockIndexedUnifiedPRArithmetic (field matchTag)
open StockIndexedUnifiedPRRawRoles (lenPR)
open StockIndexedUnifiedPRPaint (pushPR)
open StockIndexedUnifiedPRScaffold (tailPR)
open StockIndexedUnifiedPRRawPaint (paintPR)
open StockIndexedUnifiedPRRawRoles (big)
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Model M]


open StockD4CodeHeader (instr_mk frame_mk plan_mk)
open StockD4CompanionInvariant (wanted previous)
open StockD4LeafInfer (tagWord firstArg)
open StockSponsor.Static.Occurrence (target inferAt)

namespace Template
open RichGentzen (E Line Tree)
open StockIndexedSuccNeNumerical (W small pack cells)
open StockPackedPAShift (emit)
open StockIndexedSponsorPAStaticDialect (linePR rawPR opcode template)


open Static (Rep)
open Static.Provider (make5)
open Z3Source (PAAxiom)
open Aperture.Tier.RigidLazyCompiler.SourceCodes (ax)
open StockModelSourceGrammar (Parsed pickModel proof_node cannot_zero)
open StockSponsorSourceWordCheck (clauses)
open StockWordFields (nth)
open StockIndexedSponsorPAStaticDialect.Rep (paMaterial)


set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

theorem lit_le {a b : Nat} (h : a ≤ b) : (lit a : M) ≤ₚ lit b := by
  induction h with
  | refl => exact leR _
  | step _ ih => rw [lit_succ]; exact leTrans ih (leStep _)

def closed : E → Nat → Bool
  | .slot i,d => decide (i < d)
  | .abs _ a,d | .all _ a,d => closed a (d+1)
  | .succ a,d | .neg a,d => closed a d
  | .add a b,d | .mul a b,d | .eq a b,d | .ap a b,d | .conj a b,d =>
    closed a d && closed b d
  | _,_ => true

local macro "fields_e" : tactic =>
  `(tactic| simp (config := {decide := true}) only [ePM,eZeroM,eSuccM,eAddM,eMulM,
    eAbsM,eBotM,eEqM,eApM,eNegM,eConjM,eAllM,fieldM_node0_0,fieldM_node1_0,
    fieldM_node1_1,fieldM_node2_0,fieldM_node2_1,fieldM_node2_2,
    StockStackGo.lit_eq,ite_true,ite_false])

theorem wf (n : M) (a : E) : wfEM (shift n a) = O := by
  induction a <;> rw [shift,wfEM_rec] <;> fields_e <;> simp_all only [and_self,ite_true]

theorem close (n : M) (a : E) (d : Nat) (h : closed a d = true) :
    closedEM (shift n a) (lit d) = O := by
  induction a generalizing d <;> rw [shift,closedEM_rec] <;> fields_e
  all_goals simp only [closed,Bool.and_eq_true,decide_eq_true_eq] at h
  case slot i => exact ite_eq_left (show (lit i : M) <ₚ lit d from lit_le h)
  all_goals first
    | exact ite_eq_left ⟨by apply_assumption; exact h.1,by apply_assumption; exact h.2⟩
    | apply_assumption; exact h
    | rw [← lit_succ]; apply_assumption; exact h

theorem plug (n : M) (a t : E) (d : Nat) :
    plugM (shift n t) (lit d) (shift n a) = shift n (E.plug t d a) := by
  induction a generalizing d <;> rw [shift,plugM_rec,E.plug] <;> fields_e
  case slot i => split <;> rfl
  all_goals simp_all only [shift,← lit_succ,ePM,eZeroM,eSuccM,eAddM,eMulM,eAbsM,eBotM,
    eEqM,eApM,eNegM,eConjM,eAllM]

theorem upper (n : M) (a : E) (d : Nat) (h : a.roof ≤ d) :
    roofM (shift n a) ≤ₚ n ⊕ₚ lit d := by
  induction a <;> rw [shift,roofM_rec] <;> fields_e <;> rw [E.roof] at h
  case p s i =>
    rw [← addS]
    exact leAddLeft n (lit_le h)
  all_goals first
    | exact leZ _
    | exact maxM_le_iff.mpr ⟨by apply_assumption; exact (Nat.max_le.mp h).1,
        by apply_assumption; exact (Nat.max_le.mp h).2⟩
    | apply_assumption; exact h

#print axioms plug
#print axioms upper
#print axioms wf
#print axioms close
end Template
end StockSponsor.PRA.Delayed
