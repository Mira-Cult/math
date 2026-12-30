import StockSponsorPRADelayedIdentityTotal

/-!
**Search terms** · identity read | exact branch equation | syntax constructors
-/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.PRA.Delayed
open Aperture.Bridge (PR)
open Aperture.Code (one two inc pair)
open Aperture.PRA
open Aperture.PRA.StockWordFields (push_model tail_model)
open Aperture.PRA.StockPairRaw (cons_eta)
open StockD4CodeHeader (frame instr plan mk okPR and_eval eq_eval)
open StockD4CodeBasic (header sel f p)
open StockD4CodeSigned (vals fields sel_eval)
open StockD4CodeMux (mux chosen select)
open StockIndexedUnifiedPRArithmetic (field matchTag)
open StockIndexedUnifiedPRRawRoles (lenPR)
open StockIndexedUnifiedPRPaint (pushPR)
open StockIndexedUnifiedPRScaffold (tailPR)
open StockIndexedUnifiedPRRawPaint (paintPR)
open StockIndexedUnifiedPRRawRoles (big)
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Model M]


open StockD4CodeHeader (instr_mk frame_mk plan_mk)
open StockD4CompanionInvariant (wanted previous)
open StockD4LeafInfer (tagWord firstArg)
open StockSponsor.Static.Occurrence (target inferAt)

namespace Closing
open Static (Rep Branch dispatch readTag)
open Static.Identity (Data eqCase apCase negCase andCase allCase trivialCase)
open Aperture.Code (left right)
set_option maxHeartbeats 700000
open RichGentzen (E Tree Br Line)
open Static (Task Clause)
variable {X : Type} {u : X → Nat}

theorem Tree_bot_val (x : M) : at1 (Rep.Tree_bot (u:=u)).out.pr x = node0M 0 :=
  args0_M (u:=u) 0 x

theorem Line_hyp_val {a : X → E} {b : X → E}
    (ha : Rep u a) (hb : Rep u b) (x : M) :
    at1 (Rep.Line_hyp ha hb).out.pr x =
      node2M 0 (at1 ha.out.pr x) (at1 hb.out.pr x) :=
  args2_M 0 ha.out hb.out x

theorem Tree_clash_val {a : X → E} {b : X → E}
    (ha : Rep u a) (hb : Rep u b) (x : M) :
    at1 (Rep.Tree_clash ha hb).out.pr x =
      node2M 1 (at1 ha.out.pr x) (at1 hb.out.pr x) :=
  args2_M 1 ha.out hb.out x

theorem Tree_clashE_val {a : X → Line}
    (ha : Rep u a) (x : M) :
    at1 (Rep.Tree_clashE ha).out.pr x =
      node1M 2 (at1 ha.out.pr x) :=
  args1_M 2 ha.out x

theorem Tree_impossible_val {a : X → E} {b : X → Line}
    (ha : Rep u a) (hb : Rep u b) (x : M) :
    at1 (Rep.Tree_impossible ha hb).out.pr x =
      node2M 3 (at1 ha.out.pr x) (at1 hb.out.pr x) :=
  args2_M 3 ha.out hb.out x

theorem Tree_notT_val {a : X → E} {b : X → Tree}
    (ha : Rep u a) (hb : Rep u b) (x : M) :
    at1 (Rep.Tree_notT ha hb).out.pr x =
      node2M 4 (at1 ha.out.pr x) (at1 hb.out.pr x) :=
  args2_M 4 ha.out hb.out x

theorem Tree_notF_val {a : X → E} {b : X → Tree}
    (ha : Rep u a) (hb : Rep u b) (x : M) :
    at1 (Rep.Tree_notF ha hb).out.pr x =
      node2M 5 (at1 ha.out.pr x) (at1 hb.out.pr x) :=
  args2_M 5 ha.out hb.out x

theorem Tree_andT_val {a : X → E} {b : X → E} {c : X → Tree}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) (x : M) :
    at1 (Rep.Tree_andT ha hb hc).out.pr x =
      node3M 6 (at1 ha.out.pr x) (at1 hb.out.pr x) (at1 hc.out.pr x) :=
  args3_M 6 ha.out hb.out hc.out x

theorem Tree_andF_val {a : X → E} {b : X → E} {c : X → Tree} {d : X → Tree}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) (hd : Rep u d) (x : M) :
    at1 (Rep.Tree_andF ha hb hc hd).out.pr x =
      node4M 7 (at1 ha.out.pr x) (at1 hb.out.pr x) (at1 hc.out.pr x) (at1 hd.out.pr x) :=
  args4_M 7 ha.out hb.out hc.out hd.out x

theorem Tree_allT_val {a : X → Nat} {b : X → E} {c : X → E} {d : X → Tree}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) (hd : Rep u d) (x : M) :
    at1 (Rep.Tree_allT ha hb hc hd).out.pr x =
      node4M 8 (at1 ha.out.pr x) (at1 hb.out.pr x) (at1 hc.out.pr x) (at1 hd.out.pr x) :=
  args4_M 8 ha.out hb.out hc.out hd.out x

theorem Tree_fresh_val {a : X → Nat} {b : X → E} {c : X → Nat} {d : X → Tree}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) (hd : Rep u d) (x : M) :
    at1 (Rep.Tree_fresh ha hb hc hd).out.pr x =
      node4M 9 (at1 ha.out.pr x) (at1 hb.out.pr x) (at1 hc.out.pr x) (at1 hd.out.pr x) :=
  args4_M 9 ha.out hb.out hc.out hd.out x

theorem Tree_betaT_val {a : X → Nat} {b : X → E} {c : X → E} {d : X → Tree}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) (hd : Rep u d) (x : M) :
    at1 (Rep.Tree_betaT ha hb hc hd).out.pr x =
      node4M 10 (at1 ha.out.pr x) (at1 hb.out.pr x) (at1 hc.out.pr x) (at1 hd.out.pr x) :=
  args4_M 10 ha.out hb.out hc.out hd.out x

theorem Tree_betaF_val {a : X → Nat} {b : X → E} {c : X → E} {d : X → Tree}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) (hd : Rep u d) (x : M) :
    at1 (Rep.Tree_betaF ha hb hc hd).out.pr x =
      node4M 11 (at1 ha.out.pr x) (at1 hb.out.pr x) (at1 hc.out.pr x) (at1 hd.out.pr x) :=
  args4_M 11 ha.out hb.out hc.out hd.out x

theorem closing_val {l : X → List E} {d : X → Nat} {a : X → E}
    (g : Rep u l) (n : Rep u d) (p : Rep u a) (x : M) :
    at1 (g.closing n p).out.pr x = shut (at1 g.out.pr x) (at1 n.out.pr x) (at1 p.out.pr x) := by
  unfold Rep.closing Rep.renameAt
  rw [Calc_combine_M,Calc_zip_M,Rep.some,Calc_succ_M]
  rfl

def proof (a L D : M) := at1 Static.Identity.read.out.pr (pairN a (pairN L D))

theorem finish (a L D y : M) (loc : BranchAllM reader (pairN a (pairN L D))
    (fun q => F q <ₚ a) (fun q r => r = at1 Static.Identity.read.out.pr q)
    (fun r => r = y)) : proof a L D = y := by
  obtain ⟨_,rfl,h⟩ := loc.toLocalM (at1 Static.Identity.read.out.pr) (fun _ _ => rfl)
  rw [proof,value]
  refine (clause_unfold_M (Nat.le_refl _) (h.weaken (fun q r ⟨lt,e⟩ => ?_) (Nat.le_refl _))).2
  rw [height,height,fstPair]
  exact ⟨lt,total q,(value q).symm.trans e.symm⟩

#print axioms finish
#print axioms closing_val
end Closing
end StockSponsor.PRA.Delayed
