import StockSponsorPRARecodeBranchOrder

/-!
**Search terms** · admitted seed fibre | lessPR | graph-clock comparison | same-stage residual debt | arbitrary-model order embedding
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000

namespace StockSponsor.PRA.Recode
open Aperture.PRA
variable {M : Type} [Ops M] [Model M]

open StockSponsorOriginalRawProof (provesPR)
open StockSponsorSeedDomain (domainPR lessPR)
open StockSponsor.Number (checkPR closedPR)
open Aperture.Graded.Wide (literalValid)

/-- The lower input of checkPR is tested for equality with its full
reconstructed code. Upper inputs will be decoded via domain admission. -/
theorem lowerCode {v w : M} (e : at2 checkPR v w = O) :
    node3M 4 (fieldM v 1) (fieldM v 2) (fieldM v 3) = v := by
  refine Classical.byContradiction (fun h => ?_)
  unfold at2 checkPR at e
  rw [eqIfDiff,Equations.zero] at e
  · exact zeroNeOne e
  rw [node3E,fieldE,fieldE,fieldE,Equations.proj]
  exact h

theorem coordinates {p w : M} (valid : at2 domainPR p w = O) :
    ∃ b n d, w = node3M 4 b n d ∧ withdrawM n (at1 closedPR p) = S b ∧ (n = Z → d = Z) := by
  rcases ((domainPR_iff _ _).mp valid).2.2 with e|e
  · exact ⟨_,Z,Z,e.trans (seedPR_raw p),withdrawM_Z _,fun _ => rfl⟩
  have shape := (lowerCode e).symm
  rw [shape,seedPR_raw,checkPR_node3_iff,subZ] at e
  have pos := e.2.2.resolve_right (noSuccZ _)
  exact ⟨_,_,_,shape,e.2.1,fun t => False.elim (notLT _ (t ▸ pos))⟩

/-- On every word tagged by an accepted contradiction, the map uses
the actual graph branch. The finite reserve is unreachable here. -/
theorem imageBranch (v : M) (ok : at1 provesPR (F v) = O) :
    at1 image v = at3 branchPR (F v) (fieldM (G v) 2) (fieldM (G v) 3) := by
  rw [imageAt,protectEq _ _ (branchValid _ _ _ ok)]

/-- The old comparator and the graph comparator agree *after mapping*
throughout one accepted contradiction fibre. This includes all admitted
debts as well as the zero-debt marks printed by certifiedPR. -/
theorem fibreOrder (v w : M) (ok : at1 provesPR (F v) = O) (same : F v = F w)
    (a : at2 domainPR (F v) (G v) = O) (b : at2 domainPR (F w) (G w) = O) :
    at2 Aperture.Graded.Wide.literal (at1 image v) (at1 image w) = O ↔
      at2 lessPR v w = O := by
  obtain ⟨c,j,d,vw,vc,_⟩ := coordinates a
  obtain ⟨r,i,e,ww,wc,seed⟩ := coordinates b
  rw [← same] at wc
  rw [lessPR_iff,and_iff_right same,and_iff_right a,and_iff_right b,
    imageBranch v ok,imageBranch w (same ▸ ok),← same,vw,ww,
    fieldM_node3_2,fieldM_node3_3,fieldM_node3_2,fieldM_node3_3,
    checkPR_node3_iff,branchOrder _ _ _ _ _ ok seed]
  refine ⟨fun h => ⟨h.1,?_,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩
  have bill := withdrawM_add_some (m := j ⊖ₚ i) wc
  rw [invSub _ _ h.1] at bill
  exact bill.symm.trans vc

/-- No side condition on the shapes or debts is needed for preservation.
The old edge itself supplies both input admissions and the common proof. -/
theorem preserves (v w : M) (ok : at1 provesPR (F v) = O) (edge : at2 lessPR v w = O) :
    at1 literalValid (at1 image v) = O ∧ at1 literalValid (at1 image w) = O ∧
    at2 Aperture.Graded.Wide.literal (at1 image v) (at1 image w) = O := by
  obtain ⟨same,a,b,_⟩ := (lessPR_iff _ _).mp edge
  exact ⟨imageValid v,imageValid w,(fibreOrder v w ok same a b).mpr edge⟩

#print axioms lowerCode
#print axioms coordinates
#print axioms imageBranch
#print axioms fibreOrder
#print axioms preserves
end StockSponsor.PRA.Recode
