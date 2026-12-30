import StockSponsorPRADelayedPlanName

/-!
**Search terms** · NatPair | two tester roofs | packed arithmetic line | original equality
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

def pairTree (D t r d : M) :=
  let x := fieldM t 1
  let y := fieldM r 1
  let i := Numeric.isNat x
  let j := Numeric.isNat y
  let e := eEqM x y
  let b := eConjM j e
  trAndFM i b (tree t (consN (sNegM i) D))
    (trAndFM j e (tree r (consN (sNegM j) (consN (sNegM b) D))) (trClashEM d))

theorem planValue (q : Rep u plan) (x : M) :
    at1 q.NumPlan_value.out.pr x = fieldM (at1 q.Provider_link.out.pr x) 1 := by
  change at1 q.Provider_link.Term_value.out.pr x = _
  rw [Rep.Term_value,Rep_extract_M]

theorem pair_eval (q : Rep u np) (x : M) :
    at1 q.Provider_pair.out.pr x =
      pairTree (at1 q.NatPair_roof.out.pr x) (at1 q.NatPair_l.Provider_link.out.pr x)
        (at1 q.NatPair_r.Provider_link.out.pr x) (at1 q.NatPair_line.out.pr x) := by
  let l := q.NatPair_l
  let r := q.NatPair_r
  let i := l.NumPlan_value.E_number
  let j := r.NumPlan_value.E_number
  let e := l.NumPlan_value.E_eq r.NumPlan_value
  let b := j.E_conj e
  let L := i.Signed_neg.cons q.NatPair_roof
  let R := j.Signed_neg.cons (b.Signed_neg.cons q.NatPair_roof)
  let a := l.Provider_link.Numerals_number L
  let c := r.Provider_link.Numerals_number R
  change at1 (i.Tree_andF b a (j.Tree_andF e c q.NatPair_line.Tree_clashE)).out.pr x = _
  unfold a c L R b i j e l r
  simp only [Closing.Tree_andF_val,Closing.Tree_clashE_val,Rep_E_conj_M,tree_eval,
    Rep_E_eq_M,Numeric.isNat_eval,planValue,Rep_cons_M,Rep_Signed_neg_M]
  rfl

theorem numeral_eval (f : Rep u l) (m : Rep u t) (x : M) :
    at1 (f.Scope_numeral m).out.pr x = Numeric.numeral (at1 f.out.pr x) (at1 m.out.pr x) := by
  rw [Rep.Scope_numeral,Numeric.num_at]
  suffices ∀ w, Numeric.number (Numeric.oldPR f) w x = Numeric.numeral (at1 f.out.pr x) w from this _
  apply strongQF
  · unfold Numeric.numeral Numeric.number fieldM; pra_matrix
  intro w ih
  by_cases z : w = Z
  · rw [z,Numeric.number_empty,Numeric.old_name,Numeric.num_empty]
  rw [Numeric.value_rec _ _ _ z,Numeric.old_name,ih _ (fieldM_lt_any z 1),
    ih _ (fieldM_lt_any z 2),Numeric.num_step _ _ z]

theorem low_eval (f : Rep u l) (r : Rep u c) (m : Rep u t) (z : Rep u C) (x : M)
    (fit : at1 natPR (at1 m.out.pr x) ≤ₚ valAtM Z (at1 r.out.pr x)) :
    let a := at2 descriptor (at1 m.out.pr x) (at1 f.out.pr x)
    at1 (f.Provider_lowRefl r m z).out.pr x =
      pairTree (at1 z.out.pr x) a a (lnReflM (fieldM a 1)) := by
  intro a
  let h := f.Provider_self r m
  let d := (f.Scope_numeral m).Line_refl
  let q := z.NatPair_mk h h d
  change at1 q.Provider_pair.out.pr x = _
  have w : at1 q.out.pr x = pairN (at1 z.out.pr x) (pairN (at1 h.out.pr x)
      (pairN (at1 h.out.pr x) (at1 d.out.pr x))) := by
    unfold q Rep.NatPair_mk
    rw [Rep_pair_M,Rep_pair_M,Rep_pair_M]
  have e : at1 q.fieldsNatPair.out.pr x = _ := w
  rw [pair_eval,selfLink _ f r m _ _ fit,selfLink _ f r m _ _ fit]
  · rw [Rep.NatPair_roof,Rep.NatPair_line,Rep_first_M,Rep_second_M,Rep_second_M,Rep_second_M,
      e,fstPair,sndPair,sndPair,sndPair]
    unfold d a
    rw [Rep.Line_refl,args1_M,numeral_eval,read_value]; rfl
  · rw [Rep.NatPair_r,Rep_first_M,Rep_second_M,Rep_second_M,e,sndPair,sndPair,fstPair]
  · rw [Rep.NatPair_l,Rep_first_M,Rep_second_M,e,sndPair,fstPair]

#print axioms pair_eval
#print axioms low_eval
end StockSponsor.PRA.Delayed.Linked
