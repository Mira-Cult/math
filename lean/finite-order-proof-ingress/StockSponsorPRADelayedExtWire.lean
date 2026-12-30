import StockSponsorPRAFromTree
import StockSponsorPRADelayedExtShell
import SourceProofTransport.Sponsor.StockSponsorExtRefl

/-! Source-only exact arbitrary-model interpretation of the literal
constructors used by the historical Ext Rep. No new PR replacement or
accepted synthetic frame. -/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.PRA.Delayed.ExtWire
open Aperture.PRA
open RichGentzen (E Tree Br)
open StockSponsor.Static (Rep)
open Z3Source (SortTy)
open ExtShell (arrM impFM rightFM)
variable {M : Type} [Ops M] [Model M]
variable {X : Type} {u : X → Nat} {a b : X → E} {p : X → Tree} {c : X → Br}
variable {i j : X → Nat} {s : X → SortTy}

theorem fresh (hi : Rep u i) (ha : Rep u a) (hj : Rep u j) (hp : Rep u p) (z : M) :
    at1 (hi.Tree_fresh ha hj hp).out.pr z =
      trFreshM (at1 hi.out.pr z) (at1 ha.out.pr z) (at1 hj.out.pr z) (at1 hp.out.pr z) :=
  args4_M 9 hi.out ha.out hj.out hp.out z

theorem notT (ha : Rep u a) (hp : Rep u p) (z : M) :
    at1 (ha.Tree_notT hp).out.pr z = trNotTM (at1 ha.out.pr z) (at1 hp.out.pr z) :=
  args2_M 4 ha.out hp.out z

theorem notF (ha : Rep u a) (hp : Rep u p) (z : M) :
    at1 (ha.Tree_notF hp).out.pr z = trNotFM (at1 ha.out.pr z) (at1 hp.out.pr z) :=
  args2_M 5 ha.out hp.out z

theorem andT (ha : Rep u a) (hb : Rep u b) (hp : Rep u p) (z : M) :
    at1 (ha.Tree_andT hb hp).out.pr z =
      trAndTM (at1 ha.out.pr z) (at1 hb.out.pr z) (at1 hp.out.pr z) :=
  args3_M 6 ha.out hb.out hp.out z

theorem impF (ha : Rep u a) (hb : Rep u b) (hp : Rep u p) (z : M) :
    at1 (ha.StockPALeavesSymbolicThree_impF hb hp).out.pr z =
      impFM (at1 ha.out.pr z) (at1 hb.out.pr z) (at1 hp.out.pr z) := by
  change at1 ((ha.E_conj hb.E_neg).Tree_notF (ha.Tree_andT hb.E_neg (hb.Tree_notT hp))).out.pr z = _
  simp only [notF,andT,notT,Rep_E_conj_M,Rep_E_neg_M,impFM]

theorem arr (ha : Rep u a) (hb : Rep u b) (z : M) :
    at1 (ha.E_arr hb).out.pr z = arrM (at1 ha.out.pr z) (at1 hb.out.pr z) := by
  change at1 (ha.E_conj hb.E_neg).E_neg.out.pr z = _
  simp only [Rep_E_neg_M,Rep_E_conj_M,arrM]

theorem rightF (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) (z : M) :
    at1 (ha.StockPALeavesSymbolicThree_rightF hb hc).out.pr z =
      rightFM (at1 ha.out.pr z) (at1 hb.out.pr z) (at1 hc.out.pr z) := by
  change at1 (hb.Signed_neg.cons (ha.Signed_pos.cons
    (hb.E_neg.Signed_pos.cons ((ha.E_conj hb.E_neg).Signed_pos.cons hc)))).out.pr z = _
  simp only [Rep_cons_M,Rep_Signed_neg_M,Rep_Signed_pos_M,Rep_E_neg_M,Rep_E_conj_M,rightFM]

omit [Model M] in
theorem level (hs : Rep u s) (z : M) :
    at1 hs.level.out.pr z = at1 hs.out.pr z := rfl

theorem sortSet (hs : Rep u s) (z : M) :
    at1 hs.sortSet.out.pr z = S (at1 hs.out.pr z) :=
  Calc_succ_M hs.out z

theorem slot (hi : Rep u i) (z : M) :
    at1 hi.E_slot.out.pr z = node1M 1 (at1 hi.out.pr z) := args1_M 1 hi.out z

#print axioms fresh
#print axioms impF
#print axioms rightF
#print axioms sortSet
end StockSponsor.PRA.Delayed.ExtWire
