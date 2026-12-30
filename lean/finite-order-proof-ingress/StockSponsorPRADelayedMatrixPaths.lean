import StockSponsorPRADelayedPathSpec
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

open Paths (Checked ask move)
open RelateCodeModel (rawAsk rawMove)
open Linked.ReadNat (identity_ok)
open Closing (form_equal form_9)

theorem high_equality (w : Rules P R) (k : Checked R) : HighEq (High (M:=M)) := by
  intro X u v s tm tm' r p g h j q z mode clean v C s x y px py hx hy own
  rw [high_eq _ _ _ _ _ _ mode]
  have a := read_route w p g h z C mode clean px hx
  have b := read_route w p g j z C mode clean py hy
  unfold Own at own
  split
  · rename_i same
    rw [← same,render_equal] at own
    rw [render_equal]
    exact identity_ok (safe_eq _ (a.stable w).1 (b.stable w).1) (form_equal ..) own.1 own.2
  rw [render_equal,render_equal] at own
  have c := w.read (a.stable w).1 (b.stable w).1 own.1
  have d := (a.flip w).chain w (c.chain w b)
  obtain ⟨done,ok⟩ := k.eq d own.2
  unfold Rep.Matrix_equality
  dsimp only [id]
  rw [Paths.solve]
  all_goals
    simp only [Rep.Bool_false,Calc_K_M,lit_zero,Rep.Need_mk,Rep_pair_M,
      Rep.D_chain,Rep.D_flip,Rep.D_read]
    erw [args2_M,args1_M,args2_M,args2_M,term_eval,term_eval,left]
  · exact ok
  exact done

theorem high_membership (w : Rules P R) (k : Checked R) : HighMem (High (M:=M)) := by
  intro X u v s tm tm' r p g h j q z mode clean v C s x y px py hx hy own
  rw [high_mem _ _ _ _ _ _ mode]
  have a := read_route w p g h z C mode clean px hx
  have b := read_route w p g.sortSet j z C mode clean py (by rw [Rep.sortSet,Calc_succ_M]; exact hy)
  rw [Rep.sortSet,Calc_succ_M] at b
  unfold Own at own
  split
  · rename_i same
    rw [← same,render_mem] at own
    rw [render_mem]
    exact identity_ok ((b.stable w).1.1.ap (a.stable w).1.1) (form_9 ..) own.1 own.2
  rw [render_mem,render_mem] at own
  obtain ⟨done,ok⟩ := k.mem b a own.1 own.2
  unfold Rep.Matrix_moving
  dsimp only [id]
  rw [Linked.complete_eval,Paths.travel]
  · rw [Closing.Tree_clash_val]
    simp only [Rep.Bool_false,Calc_K_M,lit_zero,ExtDiagonalLink.mk,term_eval,left,right,
      Rep.sortSet]
    exact ok
  simp only [Rep.Bool_false,Calc_K_M,lit_zero,ExtDiagonalLink.mk,term_eval,left,right,
    Rep.sortSet]
  exact done

theorem after_paths (w : Rules P R) (k : Checked R) :
    TreeSound (M:=M) 27 Static.Provider.make4.out.pr :=
  subst_after_low high_inventory (high_equality w k) (high_membership w k)

#print axioms after_paths
end StockSponsor.PRA.Delayed.Covariance
