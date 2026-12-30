import StockSponsorPRADelayedJobOld
import StockSponsorPRADelayedBinaryQF

/-!
**Search terms** · recursive quantifier-free predicates | descriptor validity | gauge validity | induction transport
-/
set_option autoImplicit false
set_option warningAsError true
namespace StockSponsor.PRA.Delayed.Linked
open Aperture.Bridge (PR)
open Aperture.Code (one two pair)
open Aperture.PRA
open StockIndexedUnifiedPRTableAt (appendAt tableAt)
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Model M]
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000


def flag (t tab : M) (i : Nat) := valAtM (t ⊖ₚ S (fieldM t i)) tab = Z

-- packQF stores the ambient parameters once. The table then reads only strict subwords.
theorem tableQF (row : M → Prop → Prop → Prop → Prop)
    (h : QF (fun x : M => F x ≠ Z ∧ row (F x) (flag (F x) (G x) 2)
      (flag (F x) (G x) 3) (flag (F x) (G x) 4))) :
    ∃ P : M → Prop, QF P ∧ ∀ x, P x ↔ x ≠ Z ∧
      row x (P (fieldM x 2)) (P (fieldM x 3)) (P (fieldM x 4)) := by
  obtain ⟨q,e,eq⟩ := packQF h
  let f : PR 3 := two q (pair (.proj 0) (.proj 1)) (.proj 2)
  refine ⟨fun x => at2 (appendAt f) x e = Z,by pra_matrix,?_⟩
  intro x
  let tab := at2 (tableAt f) x e
  have read : at2 (appendAt f) x e = at2 q (pairN x tab) e := by
    rw [appendAt_eq]
    unfold at3 f
    rw [twoE,pairE,Equations.proj,Equations.proj,Equations.proj]
    rfl
  dsimp only
  rw [read,eq,fstPair,sndPair]
  by_cases z : x = Z
  · simp only [z,ne_eq,not_true_eq_false,false_and]
  unfold flag tab
  rw [priorM_tableAtM _ _ (fieldM_lt_any z 2),priorM_tableAtM _ _ (fieldM_lt_any z 3),
      priorM_tableAtM _ _ (fieldM_lt_any z 4)]

def Support (D x y d : M) :=
  x = y ∨ (Numeric.Safe Z x ∧ lineCheckM d D = O ∧ lineEndsM d = pairN x y)

def termRow (D t : M) (l r _ : Prop) :=
  let v := fieldM t 1
  let a := fieldM (fieldM t 2) 1
  let b := fieldM (fieldM t 3) 1
  let k := fieldM t 0
  Numeric.Safe Z v ∧
  ((k = lit 0 ∧ Support D (fieldM t 2) v (fieldM t 3) ∧ memM (sPosM (Numeric.isNat (fieldM t 2))) D = O) ∨
   (k = lit 1 ∧ v = eZeroM) ∨
   (k = lit 2 ∧ v = eSuccM a ∧ l) ∨
   (k = lit 3 ∧ v = eAddM a b ∧ l ∧ r) ∨
   (k = lit 4 ∧ v = eMulM a b ∧ l ∧ r))

def Terms (D : M) (P : M → Prop) := ∀ t, P t ↔ t ≠ Z ∧
  termRow D t (P (fieldM t 2)) (P (fieldM t 3)) (P (fieldM t 4))

theorem terms (D : M) : ∃ P, QF P ∧ Terms D P := by
  apply tableQF (termRow D)
  dsimp only [termRow]
  unfold Support lineCheckM lineEndsM Numeric.Safe wfEM closedEM flag valAtM run memM sPosM Numeric.isNat
    eAllM arrM eNegM eConjM eApM eSuccM eAddM eMulM Numeric.liftSlot node1M node2M
    consN pairN tri F G fieldM
  pra_matrix

#print axioms tableQF
#print axioms terms
end StockSponsor.PRA.Delayed.Linked
