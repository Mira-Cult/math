import StockSponsorPRARecodeProfile

/-!
**Search terms** · binder-sensitive formula induction | de Bruijn abstraction | two changing environments
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000

namespace StockSponsor.PRA.Recode
open Aperture.Bridge (PR)
open Aperture.Code (one two inc pair constant eqIf)
open Aperture.PRA
open Aperture.PRA.Finite
open Aperture.PRA.Finite.Printer (nodeN)
open StockModelSourceGrammar (Parsed)
open StockIndexedUnifiedPRArithmetic (field)
variable {M : Type} [Ops M] [Model M]


open Delayed.Numeric (form_case)

def advance (put : M → M → M) (a c : M) :=
  cond (fieldM a 0 ⊖ₚ lit 6) c (put c (fieldM a 1))

theorem staticArg (put : M → M → M) {j : Nat} (h : j ≤ 6) (a b c : M) :
    advance put (node2M j a b) c = c := by
  rw [advance,fieldM_node2_0,show (lit j:M) ⊖ₚ lit 6 = Z from Delayed.Template.lit_le h,condZ]

theorem scopedArg (put : M → M → M) {j : Nat} (h : 6 < j) (s a c : M) :
    advance put (node2M j s a) c = put c s := by
  rw [advance,fieldM_node2_0,fieldM_node2_1,ltDiff (Exec.ltLit h),condS]

theorem formulaRec (r : M → M → Prop) (put : M → M → M)
    (hq : QF (fun u => r (F u) (G u))) (ht : Term (fun u => put (G u) (fieldM (F u) 1)))
    (bot : ∀ c, r (node0M 0) c)
    (eq : ∀ s a b c, Parsed .term a → Parsed .term b → r (node3M 1 s a b) c)
    (mem : ∀ s a b c, Parsed .term a → Parsed .term b → r (node3M 2 s a b) c)
    (neg : ∀ a c, Parsed .formula a → r a c → r (node1M 3 a) c)
    (bin : ∀ j a b c, (j = 4 ∨ j = 5 ∨ j = 6) → Parsed .formula a → Parsed .formula b →
      r a c → r b c → r (node2M j a b) c)
    (bind : ∀ j s a c, (j = 7 ∨ j = 8) → Parsed .formula a → r a (put c s) → r (node2M j s a) c) :
    ∀ a c, Parsed .formula a → r a c := by
  refine formInd r (advance put) hq ?_ ?_
  · unfold advance
    unfold G F fieldM at ht ⊢
    pra_matrix <;> exact ht
  intro f c ok l u
  cases form_case f ok with
  | bot => exact bot c
  | eq s a b ha hb => exact eq s a b c ha hb
  | mem s a b ha hb => exact mem s a b c ha hb
  | neg a ha =>
    rw [fieldM_node1_1] at l
    exact neg a c ha (l ha)
  | imp a b ha hb | conj a b ha hb | disj a b ha hb =>
    rw [fieldM_node2_1] at l
    rw [fieldM_node2_2,staticArg _ (by decide)] at u
    exact bin _ _ _ _ (by decide) ha hb (l ha) (u hb)
  | all s a ha | ex s a ha =>
    rw [fieldM_node2_2,scopedArg _ (by decide)] at u
    exact bind _ _ _ _ (by decide) ha (u ha)

#print axioms formulaRec
end StockSponsor.PRA.Recode
