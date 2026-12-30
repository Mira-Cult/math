import StockSponsorPRADelayedMatrixJobs

/-!
**Search terms** · EqSubst | Matrix soundness | signed children | variance | introduction rules
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
namespace StockSponsor.PRA.Delayed.Covariance
open Aperture.Bridge (PR)
open Aperture.PRA
open Aperture.Code (inc)
open Static (Rep Branch)
open Static.Matrix (rules View)
open StockD4BotRender (entryTag)
open Z3Source (Fm SortTy Tm)
open RichGentzen (E Br Tree)
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Model M]
variable {X : Type} {u : X → Nat} {v : X → View} {f : X → Fm} {c : X → Br}

open Static (Task Clause Calc)
open StockNatMatrixCov (Cell)
open Static.Matrix (Slot)
open StockIndexedUnifiedPRRawPaintRows (mapVec)

open Numeric (held)
open StockModelOrderedCat (size)
open StockModelEmptyGuardRoster (binary_m)
variable {s : X → SortTy} {a : X → E} {i : X → Nat}

open Numeric (bindScope guard slot guard_rep bind_eval level_val slot_eval)
open Linked (rightF rightT impF applyT rightF_eval rightT_eval impF_eval)
open Closing (proof)

open Numeric
open StockModelSourceGrammar (Parsed)

open Closing (inside check_deny check_affirm check_split check_offer)
open Linked (pairTerm binaryTerm wordTerm secondTerm atTerm Below Covers)

variable {I : M → Prop}

theorem bot (v C : M) : Accept I (node0M 0) v C := by
  intro _ _ own
  have e : build (node0M 0) v C = node0M 0 := by
    apply finish
    unfold table menu
    refine dispatch_hit_all_M (i:=0) ((fm_tag (node0M 0) (pairN v C)).trans (fieldM_node0_0 ..))
      rfl (pure_all_M ?_)
    exact Closing.Tree_bot_val _
  rw [e]
  have p := own.1
  rw [render_bottom] at p
  exact Closing.check_bot p

theorem Laws.negative (h : Laws I) (f v C : M) (pf : Parsed .formula f)
    (ih : Valid I (negJob f v C)) : Accept I (node1M 3 f) v C := by
  intro _ inv own
  obtain ⟨p,n⟩ := own
  rw [render_neg] at p n
  rw [Covariance.neg]
  apply check_deny p
  apply check_affirm (memM_cons_tail n)
  apply (valid_job ..).mp ih pf (h.neg _ _ _ inv)
  unfold Own reverse
  rw [(rev_scopes ..).1,(rev_scopes ..).2]
  exact ⟨inside ..,memM_cons_tail (inside ..)⟩

theorem Laws.conjunction (h : Laws I) (f g v C : M) (pf : Parsed .formula f) (pg : Parsed .formula g)
    (l : Valid I (conjLeft f g v C)) (r : Valid I (conjRight f g v C)) :
    Accept I (node2M 5 f g) v C := by
  intro _ inv own
  obtain ⟨p,n⟩ := own
  rw [render_and] at p n
  rw [conj_eq]
  apply check_split p
  apply check_offer (memM_cons_tail (memM_cons_tail n))
  · exact (valid_job ..).mp l pf (h.conj _ _ _ _ inv).1 ⟨memM_cons_tail (inside ..),inside ..⟩
  exact (valid_job ..).mp r pg (h.conj _ _ _ _ inv).2
    ⟨memM_cons_tail (memM_cons_tail (inside ..)),inside ..⟩

theorem Laws.implication (h : Laws I) (f g v C : M) (pf : Parsed .formula f) (pg : Parsed .formula g)
    (l : Valid I (impLeft f g v C)) (r : Valid I (impRight f g v C)) :
    Accept I (node2M 4 f g) v C := by
  intro _ inv own
  obtain ⟨p,n⟩ := own
  rw [render_imp] at p n
  rw [imp_eq]
  apply check_deny p
  apply check_affirm (memM_cons_tail n)
  apply check_split (inside ..)
  apply check_offer (memM_cons_tail (memM_cons_tail (memM_cons_tail (inside ..))))
  · apply (valid_job ..).mp l pf (h.imp _ _ _ _ inv).1
    unfold Own reverse
    rw [(rev_scopes ..).1,(rev_scopes ..).2]
    exact ⟨memM_cons_tail (inside ..),inside ..⟩
  apply check_affirm (inside ..)
  apply check_deny (memM_cons_tail (memM_cons_tail (memM_cons_tail (inside ..))))
  exact (valid_job ..).mp r pg (h.imp _ _ _ _ inv).2 ⟨memM_cons_tail (inside ..),inside ..⟩

theorem Laws.disjunction (h : Laws I) (f g v C : M) (pf : Parsed .formula f) (pg : Parsed .formula g)
    (l : Valid I (disjLeft f g v C)) (r : Valid I (disjRight f g v C)) :
    Accept I (node2M 6 f g) v C := by
  intro _ inv own
  obtain ⟨p,n⟩ := own
  rw [render_or] at p n
  rw [disj_eq]
  apply check_deny p
  apply check_affirm (memM_cons_tail n)
  apply check_split (inside ..)
  apply check_offer (memM_cons_tail (memM_cons_tail (memM_cons_tail (inside ..))))
  · apply check_affirm (inside ..)
    apply check_deny (memM_cons_tail (memM_cons_tail (inside ..)))
    exact (valid_job ..).mp l pf (h.disj _ _ _ _ inv).1 ⟨memM_cons_tail (inside ..),inside ..⟩
  apply check_affirm (inside ..)
  apply check_deny (memM_cons_tail (memM_cons_tail (memM_cons_tail (inside ..))))
  exact (valid_job ..).mp r pg (h.disj _ _ _ _ inv).2 ⟨memM_cons_tail (inside ..),inside ..⟩

theorem opened_scopes (s f v H i n : M) (pf : Parsed .formula f)
    (hv : StableScope (lscope v) ∧ StableScope (rscope v))
    (sub : SubOwn s f v (ePM s n) H) :
    Own f (extend v s (ePM s n) H i) H := by
  unfold Own
  rw [(extend_scopes ..).1,(extend_scopes ..).2]
  unfold SubOwn argL argR at sub
  rwa [open_stable _ _ _ _ pf hv.1,open_stable _ _ _ _ pf hv.2] at sub

theorem Laws.universal (h : Laws I) (s f v C : M) (pf : Parsed .formula f)
    (ih : Valid I (allJob s f v C)) : Accept I (node2M 7 s f) v C := by
  intro _ inv own
  rw [all_eq]
  apply all_check _ _ _ _ _ own
  intro H sub
  exact (valid_job ..).mp ih pf (h.all _ _ _ _ inv)
    (opened_scopes _ _ _ H _ _ pf (h.scopes _ _ _ inv) sub)

theorem Laws.existential (h : Laws I) (s f v C : M) (pf : Parsed .formula f)
    (ih : Valid I (exJob s f v C)) : Accept I (node2M 8 s f) v C := by
  intro _ inv own
  rw [ex_eq]
  apply ex_check _ _ _ _ _ own
  intro H sub
  exact (valid_job ..).mp ih pf (h.ex _ _ _ _ inv)
    (opened_scopes _ _ _ H _ _ pf (h.scopes _ _ _ inv) sub)

#print axioms Laws.universal
#print axioms Laws.existential
#print axioms Laws.implication
#print axioms Laws.disjunction
#print axioms Laws.conjunction
#print axioms Laws.negative
#print axioms bot
end StockSponsor.PRA.Delayed.Covariance
