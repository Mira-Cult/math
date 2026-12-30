import StockSponsorPRADelayedMatrixProfile
/-!
**Search terms** · EqSubst | QF invariant | formula demand | de Bruijn depth | formPR
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
namespace StockSponsor.PRA.Delayed.Covariance
open Aperture.PRA
open StockD4NominalSourceLegal (nominalScope cons_iff)
open StockModelOrderedCat (size size_cons size_zero)
open StockPairRaw (cons_eta)
open Numeric
variable {M : Type} [Ops M] [Model M]

open Aperture.Bridge (PR)
open StockIndexedSourcePRScope (formPR formStep natPR termPR testTag compareCoord)
open StockIndexedSourcePRWell (wfPR depthTest depthTestStep)
open StockIndexedUnifiedPRTableAt (appendAt tableAt)
open StockLegacyInitGate (equalEval)
open StockWordFields (const_model)
open StockStackGo (lit_eq)
attribute [local instance] Classical.propDecidable

def Uses (f s i : M) := s <ₚ width f ∧ i <ₚ need f s

theorem neg_coord (f m : M) : coord (node1M 3 f) m = coord f m := by
  rw [coord_rec (node1M 3 f) m (Equations.nz _)]
  simp (config := {decide:=true}) only [fieldM_node1_0,fieldM_node1_1,lit_eq,ite_true,ite_false]

theorem bin_coord (j : Nat) (f g m : M) (hj : j = 4 ∨ j = 5 ∨ j = 6) :
    coord (node2M j f g) m = join (coord f m) (coord g m) m := by
  rw [coord_rec (node2M j f g) m (Equations.nz _)]
  rcases hj with rfl|rfl|rfl <;>
    simp (config := {decide:=true}) only [fieldM_node2_0,fieldM_node2_1,fieldM_node2_2,lit_eq,ite_true,ite_false]

theorem bind_coord (j : Nat) (s f m : M) (hj : j = 7 ∨ j = 8) :
    coord (node2M j s f) m = gate s (coord f m) m := by
  rw [coord_rec (node2M j s f) m (Equations.nz _)]
  rcases hj with rfl|rfl <;>
    simp (config := {decide:=true}) only [fieldM_node2_0,fieldM_node2_1,fieldM_node2_2,lit_eq,ite_false]

theorem bin_tag {j : Nat} {f g : M} (hj : j = 4 ∨ j = 5 ∨ j = 6)
    (h : tagged (node2M j f g)) : tagged f ∧ tagged g := by
  unfold tagged at *
  rw [bin_coord _ _ _ _ hj,join,condZ] at h
  by_cases e : coord f Z = Z
  · rw [e,condZ] at h
    exact False.elim (h rfl)
  rw [condNZ e] at h
  exact ⟨e,h⟩

theorem bin_uses {j : Nat} {f g t i : M} (hj : j = 4 ∨ j = 5 ∨ j = 6)
    (h : Uses f t i ∨ Uses g t i) : Uses (node2M j f g) t i := by
  unfold Uses width need at *
  rw [bin_coord _ _ _ _ hj,bin_coord _ _ _ _ hj,join,join,condNZ oneNeZero,condS]
  rcases h with h|h
  · exact ⟨leTrans h.1 (le_maxM_left ..),leTrans h.2 (le_maxM_left ..)⟩
  exact ⟨leTrans h.1 (le_maxM_right ..),leTrans h.2 (le_maxM_right ..)⟩

theorem bind_tag {j : Nat} {s f : M} (hj : j = 7 ∨ j = 8)
    (h : tagged (node2M j s f)) : tagged f := by
  unfold tagged at *
  rwa [bind_coord _ _ _ _ hj,gate,condZ] at h

theorem bind_uses {j : Nat} {s f t i : M} (hj : j = 7 ∨ j = 8)
    (h : Uses f t (if s = t then S i else i)) : Uses (node2M j s f) t i := by
  constructor
  · rw [width,bind_coord _ _ _ _ hj,gate,condNZ oneNeZero,ite_eq_left rfl]
    exact leTrans h.1 (le_maxM_right ..)
  have ne : S (S t) ≠ O := fun e => Equations.nz _ (Equations.inj _ _ e)
  rw [need,bind_coord _ _ _ _ hj,gate,condS,ite_eq_right ne]
  have lt := h.2
  by_cases e : s = t
  · rw [ite_eq_left e] at lt
    rw [ite_eq_left (by rw [e])]
    have nz : need f t ≠ Z := fun u => notLT (S i) (leTrans lt (by rw [u]; exact leZ _))
    rw [← pos nz] at lt
    exact lePred lt
  rw [ite_eq_right (fun k => e (Equations.inj _ _ (Equations.inj _ _ k)).symm)]
  rw [ite_eq_right e] at lt
  exact lt

#print axioms bin_tag
#print axioms bin_uses
#print axioms bind_uses
end StockSponsor.PRA.Delayed.Covariance
