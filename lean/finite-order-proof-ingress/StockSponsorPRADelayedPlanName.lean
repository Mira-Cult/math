import StockSponsorPRADelayedBodyCheck
import StockSponsorPRADelayedSetReflTyped
import StockSponsorPRADelayedSetReflBytes

/-!
**Search terms** · natural EqRefl | Provider.values | bounded source variables | linked plan
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000
namespace StockSponsor.PRA.Delayed.Linked
open Aperture.Bridge (PR)
open Aperture.PRA
open StockIndexedUnifiedPRScaffold (lookupPR dropPR tailPR)
open StockModelOrderedCat (size len_map)
open StockModelEmptyGuardRoster (binary_m)
open StockWordFields (nth)
open StockIndexedSourcePRScope (natPR)
open Static (Rep)
open RichGentzen (E Br Line)
open Z3Source (Ctx SortTy NumTm Tm)
open StockNatMatrixCov (NumPlan NatPair)
open Numeric (readName describePR)
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Model M]
variable {X : Type} {u : X → Nat} {l : X → Static.Scope} {c : X → Ctx}
variable {t : X → NumTm} {h : X → Tm} {a : X → E} {s : X → SortTy} {C : X → Br}
variable {plan : X → NumPlan} {np : X → NatPair}

theorem lookup_hit {i w : M} (h : i <ₚ size w) :
    at2 lookupPR i w = S (valAtM i w) := by
  have live : run tailPR i w ≠ Z := by
    intro e
    have len := len_run_tail w i
    rw [e,lenPR_Z] at len
    exact (StockModelSourceGrammar.diff_strict ..).mpr h len.symm
  rw [lookupPR_eval,show at2 dropPR i w = run tailPR i w from rfl,headPR_eval,condNZ live]
  rfl

theorem value_at (f : Rep u l) (r : Rep u c) (i x : M)
    (fit : i <ₚ valAtM Z (at1 r.out.pr x)) :
    let xs := at1 (f.Provider_values r).out.pr x
    i <ₚ size xs ∧ valAtM i xs = readName (at1 f.out.pr x) Z i := by
  dsimp only
  rw [Rep.Provider_values,tabulate_eval,range_rep,Roster.depth_eval,Rep.sortNat,Calc_K_M,lit_zero,
    len_map,indices_size]
  have lt : i <ₚ size (indices (valAtM Z (at1 r.out.pr x))) := by rw [indices_size]; exact fit
  refine ⟨fit,(Anchored.mapAt_lookup _ _ lt).trans ?_⟩
  rw [indices_at _ _ fit,binary_m,nm]

abbrev planName (q : Rep u plan) :=
  ((q.NumPlan_values.param Nat).List_getD (Rep.item u) Rep.E_zero)
abbrev planCell (q : Rep u plan) :=
  ((q.NumPlan_layout.param Nat).get? (Rep.item (A:=Nat) u)).getD
    ((planName q).Basis_mk (Rep.K 0) (planName q).Line_refl)

theorem decode_hit (q : Rep u plan) (i x y : M)
    (hit : at2 lookupPR i (F (G (at1 q.out.pr x))) = S y) :
    at1 (planName q).out.pr (pairN i x) = y := by
  rw [planName,Rep.List_getD,Rep_change_M]
  apply Numeric.getD_val
  rw [Rep.get?,Calc_combine_M,Rep.nat,item_rep,param_rep,Rep.NumPlan_values,Rep_first_M,Rep_second_M]
  exact hit

def planSource (q : Rep u plan) : PR 2 :=
  let z := planCell q
  Static.binary (z.Basis_atSource.Term_old (planName q) z.Basis_toTarget).out.pr

theorem planSource_hit (q : Rep u plan) (f : Rep u l) (r : Rep u c) (m : Rep u t)
    (i x : M) (eq : at1 q.out.pr x = at1 (f.Provider_self r m).out.pr x)
    (fit : i <ₚ valAtM Z (at1 r.out.pr x)) :
    at2 (planSource q) i x = at2 variablePR i (at1 f.out.pr x) := by
  let y := readName (at1 f.out.pr x) Z i
  let z := Rep.K (u:=u) 0
  rw [Rep.Provider_self,Rep.NumPlan_mk,Rep_pair_M,Rep_pair_M] at eq
  have dec : at1 (planName q).out.pr (pairN i x) = y := by
    apply decode_hit
    rw [eq,sndPair,fstPair]
    obtain ⟨bound,e⟩ := value_at f r i x fit
    rw [lookup_hit bound,e]
  have lt : i <ₚ size (at1 (layout f r z).out.pr x) := by
    rw [layout,Rep.StockTheoryNatCovKits_selfLayout,tabulate_eval,range_rep,len_map,indices_size,
      Roster.depth_eval,Rep.sortNat,Calc_K_M,lit_zero]
    exact fit
  have val : at1 (planCell q).out.pr (pairN i x) =
      pairN y (pairN (at1 z.out.pr x ⊕ₚ i) (lnReflM y)) := by
    unfold planCell
    apply Numeric.getD_val
    rw [Rep.get?,Calc_combine_M,Rep.nat,item_rep,param_rep,Rep.NumPlan_layout,
      Rep_second_M,Rep_second_M]
    change at2 lookupPR i (G (G (at1 q.out.pr x))) = _
    rw [eq,sndPair,sndPair,lookup_hit lt,entry f r z i x lt]
  unfold planSource Rep.Term_old Rep.Basis_atSource Rep.Basis_toTarget
  rw [binary_m,args3_M,dec,Rep_first_M,Rep_second_M,Rep_second_M,variable_val]
  unfold Rep.fromBasis
  rw [val,fstPair,sndPair,sndPair]

theorem planLink (q : Rep u plan) (x : M) :
    at1 q.Provider_link.out.pr x = at2 (describePR (planSource q)) (F (at1 q.out.pr x)) x := by
  unfold Rep.Provider_link Rep.describe Static.NumFold.read
  rw [Calc_combine_M,Calc_input_M,Rep.NumPlan_term,Rep_first_M]
  rfl

theorem bounded_describe (v : PR 2) (d x b : M)
    (ok : ∀ i, i <ₚ d → at2 v i x = at2 variablePR i b) :
    ∀ w, at1 natPR w ≤ₚ d → at2 (describePR v) w x = at2 descriptor w b := by
  apply strongQF
  · unfold LEq; pra_matrix
  intro w ih le
  unfold descriptor
  by_cases nz : w = Z
  · rw [nz,empty,empty]
    rw [Key.depth_var w (by rw [nz,fieldM_Z,lit_zero]),nz,fieldM_Z] at le
    exact ok _ le
  have l := ih _ (fieldM_lt_any nz 1)
  have r := ih _ (fieldM_lt_any nz 2)
  rw [depth_rec _ nz] at le
  unfold descriptor at l r
  unfold describePR at l r ⊢
  rw [Numeric.step_eq _ _ _ _ _ _ _ nz,Numeric.step_eq variablePR _ _ _ _ _ _ nz]
  split
  · rename_i h; rw [ite_eq_left h] at le; exact ok _ le
  rename_i h
  rw [ite_eq_right h] at le
  split
  · rfl
  rename_i k
  rw [ite_eq_right k] at le
  split
  · rename_i g; rw [ite_eq_left g] at le; rw [l le]
  rename_i g
  rw [ite_eq_right g,maxM_le_iff] at le
  rw [l le.1,r le.2]

theorem selfLink (q : Rep u plan) (f : Rep u l) (r : Rep u c) (m : Rep u t)
    (x : M) (eq : at1 q.out.pr x = at1 (f.Provider_self r m).out.pr x)
    (fit : at1 natPR (at1 m.out.pr x) ≤ₚ valAtM Z (at1 r.out.pr x)) :
    at1 q.Provider_link.out.pr x = at2 descriptor (at1 m.out.pr x) (at1 f.out.pr x) := by
  have same := bounded_describe _ _ _ _ (fun i => planSource_hit q f r m i x eq)
  rw [planLink,eq,Rep.Provider_self,Rep.NumPlan_mk,Rep_pair_M,fstPair]
  exact same _ fit

#print axioms planSource_hit
#print axioms bounded_describe
#print axioms selfLink
end StockSponsor.PRA.Delayed.Linked
