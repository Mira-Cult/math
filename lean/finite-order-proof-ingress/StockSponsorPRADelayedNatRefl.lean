import StockSponsorPRADelayedPairChecked

/-!
**Search terms** · natural reflexivity | actual make3 | signed source frame | admitted numeral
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

open Static.Occurrence (target inferAt)
open StockD4SourceRoofFactor (neg_cons)
open StockD4NominalSourceLegal (nominalScope)
open Closing (inside)
open StockModelCutInference (seqM)
open StockD4OldRootSigned (rootG)

open Static.Provider (make0 make1 make2 make3 make4)
open StockModelSourceReflTerm (rule)

theorem select_low (f : Rep u l) (r : Rep u c) (g : Rep u s) (m : Rep u h) (z : Rep u C)
    (x : M) (hs : at1 g.out.pr x = Z) :
    at1 (f.Provider_refl r g m z).out.pr x = at1 (f.Provider_lowRefl r m.Port_digit z).out.pr x := by
  let nat := Rep.sortNat (u:=u)
  let lo := f.Provider_lowRefl r m.Port_digit z
  let hi := f.Provider_highRefl g.Static_below m z
  change at1 (g.out.pick nat.out lo.out hi.out).pr x = at1 lo.out.pr x
  rw [Calc_pick_M,hs]
  have hn : at1 nat.out.pr x = Z := by rw [show nat = Rep.sortNat from rfl,Rep.sortNat,Calc_K_M,lit_zero]
  rw [hn,ite_eq_left rfl]

theorem natural_word (f : Rep u l) (r : Rep u c) (g : Rep u s) (m : Rep u h) (z : Rep u C)
    (x t : M) (hs : at1 g.out.pr x = Z) (ht : at1 m.out.pr x = node1M 0 t)
    (fit : at1 natPR t ≤ₚ valAtM Z (at1 r.out.pr x)) :
    let a := at2 descriptor t (at1 f.out.pr x)
    at1 (f.Provider_refl r g m z).out.pr x = pairTree (at1 z.out.pr x) a a (lnReflM (fieldM a 1)) := by
  have e : at1 m.Port_digit.out.pr x = t := by
    rw [digit _ _ (by rw [ht,fieldM_node1_0]),ht,fieldM_node1_1]
  rw [select_low _ _ _ _ _ _ hs,low_eval _ _ _ _ _ (by rw [e]; exact fit),e]

theorem natural_make (t c b D : M) (fit : at1 natPR t ≤ₚ valAtM Z c) :
    let a := at2 descriptor t b
    at1 make3.out.pr (pairN (reqM b c D) (rule Z (node1M 0 t))) =
      pairTree D a a (lnReflM (fieldM a 1)) := by
  intro a
  unfold make3
  rw [natural_word _ _ _ _ _ _ t]
  · simp only [Rep.Request_target,Rep.Scope_trace,Rep_first_M,Rep_second_M,Rep.requestFields,
      Rep_ofInput_M,reqM,fstPair,sndPair]
    <;> rfl
  · rw [Rep_extract_M,Rep_second_M,Rep_ofInput_M,sndPair,rule,fieldM_node2_1]
  · rw [Rep_extract_M,Rep_second_M,Rep_ofInput_M,sndPair,rule,fieldM_node2_2]
  · simp only [Rep.Request_context,Rep_first_M,Rep_second_M,Rep.requestFields,
      Rep_ofInput_M,reqM,fstPair,sndPair]
    exact fit

theorem natural_refl (t c b : M) (h : Source 26 (rule Z (node1M 0 t)) c b) :
    let p := rule Z (node1M 0 t)
    treeCheckM (at1 make3.out.pr (requestAt p c b))
      (at1 target.out.pr (pairN p (pairN c b))) = O := by
  intro p
  obtain ⟨eq,typed⟩ := StockModelSourceReflTerm.actual _ _ c b h.1 h.2.2.1
  obtain ⟨fit,depth⟩ := Key.limits _ _ _ typed
  rw [Key.need,fieldM_node1_0,ite_eq_left rfl,fieldM_node1_1] at depth
  let D := at1 target.out.pr (pairN p (pairN c b))
  obtain ⟨P,hp,rows⟩ := terms D
  have v := admitted_source eq h.2.2.2.2 hp rows fit t depth
  have mem := refl_member p c b t eq
  have line := lineCheck_refl (fieldM (at2 descriptor t b) 1) D
  unfold requestAt p
  rw [natural_make _ _ _ _ depth]
  exact pair_checked hp rows v v (keeps_self D) mem line.1 line.2

#print axioms natural_make
#print axioms natural_refl
end StockSponsor.PRA.Delayed.Linked
