import StockSponsorPRADelayedPathDirection
/-!
**Search terms** · EqSubst | matrix atomic dispatch | numeral sort | set index
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
namespace StockSponsor.PRA.Delayed.Covariance
open Aperture.PRA
open Static (Task Clause Calc Rep)
open Static.Matrix (View tyRules indexRules)
open Numeric
open StockIndexedSourcePRScope (natPR)
open StockModelSourceGrammar (Parsed)
open Z3Source (SortTy Tm NumTm)
open RichGentzen (Br E Tree)
open Linked (bit_eval digit)
variable {M : Type} [Ops M] [Model M]
variable {X : Type} {u : X → Nat} {s t : X → SortTy} {tm tm' : X → Tm} {v : X → View}
variable {r : X → Br} {a b : X → E}
attribute [local instance] Classical.propDecidable

open StockModelOrderedCat (size)
open Linked (lookup_hit descriptor read_value)
open Paths (Route Rules of_direction)
variable {P R : M → M → Prop}

theorem tagged_link {n : X → NumTm} (p : Rep u v) (q : Rep u n) (z C : M)
    (mode : F (at1 p.out.pr z) ≠ Z)
    (supply : ∀ i, i <ₚ at1 natPR (at1 q.out.pr z) → High (at1 p.out.pr z) C Z i) :
    at1 (p.View_nums.Matrix_tagged q).Provider_link.out.pr z =
      at2 descriptor (at1 q.out.pr z) (lscope (at1 p.out.pr z)) := by
  apply plan_link
  · rw [Rep.Matrix_tagged,Rep.NumPlan_mk,Rep_pair_M,fstPair]
  intro i lt
  obtain ⟨_,h,e,_⟩ := (supply i lt mode).1 rfl
  have v : at1 p.View_nums.out.pr z = nums (at1 p.out.pr z) := by
    simp only [Rep.View_nums,Rep.fieldsView,Rep_first_M,Rep_second_M,nums]
  rw [Access,Rep.Matrix_tagged,Rep.NumPlan_mk,Rep_pair_M,sndPair,Rep_pair_M,fstPair,sndPair]
  rw [tab_size,tab_at _ _ _ _ _ (by rw [v]; exact h),v,lookup_hit h,e]
  simp only [Rep.Basis_mk,Rep_pair_M,Rep.Line_refl,args1_M,item_rep,fstPair,sndPair]
  exact ⟨rfl,h,rfl,rfl⟩

theorem read_route (w : Rules P R) (p : Rep u v) (g : Rep u s) (h : Rep u tm) (z C : M)
    (mode : F (at1 p.out.pr z) ≠ Z) (clean : Clean (at1 p.out.pr z))
    (px : Parsed .term (at1 h.out.pr z))
    (hx : Input High (at1 p.out.pr z) C (at1 g.out.pr z) (at1 h.out.pr z)) :
    Route R (at1 g.out.pr z) C (at1 (p.Matrix_read g h).out.pr z)
      (term (at1 h.out.pr z) (lscope (at1 p.out.pr z)))
      (term (at1 h.out.pr z) (rscope (at1 p.out.pr z))) := by
  obtain ⟨l,r⟩ := supplied_stable clean px hx
  by_cases e : at1 g.out.pr z = Z
  · rw [e] at hx
    obtain ⟨i,xi,_,li⟩ := hx.digit px
    have tx : fieldM (at1 h.out.pr z) 0 = lit 0 := by rw [xi,fieldM_node1_0]
    have dx : at1 h.Port_digit.out.pr z = i := (digit _ _ tx).trans (by rw [xi,fieldM_node1_1])
    have link := tagged_link p h.Port_digit z C mode (by rw [dx]; exact li)
    unfold Rep.Matrix_read
    dsimp only [id]
    rw [sort_if,ite_eq_left e,Rep.D_term,args1_M,link,dx,e,xi,digit_form,digit_form]
    have eq := same_digits _ _ _ mode li i (leR _)
    rw [← eq]
    rw [xi,digit_form] at l
    apply w.term l _ (read_value ..)
    refine described (w.digits.rows C) (w.digits.qf.atRoof _) _ _ (fun s j => stored_read _ s j clean.1)
      ?_ i (leR _)
    intro j lt
    have pos := ((li j lt mode).1 rfl).2.2.2
    rwa [Numeric.guard,condZ] at pos
  exact of_direction w l r (read_direction p g h z C mode e px hx)

#print axioms tagged_link
#print axioms read_route
end StockSponsor.PRA.Delayed.Covariance
