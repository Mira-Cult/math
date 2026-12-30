import StockSponsorPRADelayedMatrixSupply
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

open Linked (Keeps keeps_self)
variable {R : M → M → M → M → Prop}

theorem IssuedAt.push {s x H k : M} (e : IssuedAt s x H k) (a : M) :
    IssuedAt s x (consN a H) (S k) := by
  unfold IssuedAt
  rw [size_cons,valAtM_cons_S]
  exact ⟨e.1,leSucc e.2.1,e.2.2⟩

theorem first_guard (s C H : M) :
    IssuedAt s (issued s C) (consN (sPosM (guard s (issued s C))) H) Z :=
  ⟨⟨safe_p ..,lift_p ..⟩,(full _).here⟩

theorem universal_guard (s f v C : M) :
    IssuedAt s (issued s C) (allFrame s f v C) (lit 5) := by
  iterate 5 apply IssuedAt.push
  exact first_guard ..

theorem existential_guard (s f v C : M) :
    IssuedAt s (issued s (negLeft s f v C)) (exFrame s f v C) (lit 4) := by
  iterate 4 apply IssuedAt.push
  exact first_guard ..

theorem Inventory.preserved (h : Inventory R) : Preserved (Ready R) where
  qf := ready_qf h.test
  seed := h.seed
  neg f v C r := by
    rw [negJob,ready_job]
    rw [ready_job] at r
    simp only [Supply,tagged,width,need,neg_coord] at r
    apply h.turn _ r
    iterate 2 apply Keeps.push
    exact keeps_self _
  imp f g v C r := by
    rw [impLeft,impRight,ready_job,ready_job]
    rw [ready_job] at r
    obtain ⟨l,m⟩ := binary (by decide) r
    constructor
    · apply h.turn _ l
      iterate 5 apply Keeps.push
      exact keeps_self _
    apply h.weaken m
    iterate 7 apply Keeps.push
    exact keeps_self _
  conj f g v C r := by
    rw [conjLeft,conjRight,ready_job,ready_job]
    rw [ready_job] at r
    obtain ⟨l,m⟩ := binary (by decide) r
    constructor
    · apply h.weaken l
      iterate 3 apply Keeps.push
      exact keeps_self _
    apply h.weaken m
    iterate 3 apply Keeps.push
    exact keeps_self _
  disj f g v C r := by
    rw [disjLeft,disjRight,ready_job,ready_job]
    rw [ready_job] at r
    obtain ⟨l,m⟩ := binary (by decide) r
    constructor
    · apply h.weaken l
      iterate 7 apply Keeps.push
      exact keeps_self _
    apply h.weaken m
    iterate 7 apply Keeps.push
    exact keeps_self _
  all s f v C r := by
    simp only [allJob,ready_job]
    rw [ready_job] at r
    apply h.bind (by decide) r _ (universal_guard ..)
    iterate 9 apply Keeps.push
    exact keeps_self _
  ex s f v C r := by
    simp only [exJob,ready_job]
    rw [ready_job] at r
    apply h.bind (by decide) r _ (existential_guard ..)
    iterate 9 apply Keeps.push
    exact keeps_self _

#print axioms universal_guard
#print axioms existential_guard
#print axioms Inventory.preserved
end StockSponsor.PRA.Delayed.Covariance
