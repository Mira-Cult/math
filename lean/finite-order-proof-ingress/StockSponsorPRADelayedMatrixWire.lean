import StockSponsorPRADelayedMatrixOwners

/-!
**Search terms** · EqSubst | source inference | initial signed occurrences | matrix view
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

open Static.Occurrence (target inferAt)
open StockD4SourceRoofFactor (neg_cons pos_cons)
open StockD4NominalSourceLegal (nominalScope)
open StockIndexedSourcePRTermCheck (termHasPR)
open StockIndexedSourcePRWell (wfPR)


variable {l : X → Static.Scope} {k : X → Z3Source.Ctx} {y : X → E} {t : X → Tree}
variable {m n : X → Tm}

def unpack (x y C : M) := consN (sPosM (isNat y)) (consN (sPosM (eEqM x y))
    (consN (sPosM (isNat x)) (consN (sPosM (eConjM (isNat y) (eEqM x y))) C)))

def wrap (x y t : M) := node3M 6 (isNat x) (eConjM (isNat y) (eEqM x y))
    (node3M 6 (isNat y) (eEqM x y) t)

theorem unpack_val (p : Rep u a) (q : Rep u y) (r : Rep u c) (z : M) :
    at1 (p.Provider_unpack q r).out.pr z = unpack (at1 p.out.pr z) (at1 q.out.pr z) (at1 r.out.pr z) := by
  unfold Rep.Provider_unpack
  simp only [id,Rep_cons_M,Rep_Signed_pos_M,isNat_eval,Rep_E_eq_M,Rep_E_conj_M]
  rfl

theorem wrap_val (p : Rep u a) (q : Rep u y) (r : Rep u t) (z : M) :
    at1 (p.Provider_wrap q r).out.pr z = wrap (at1 p.out.pr z) (at1 q.out.pr z) (at1 r.out.pr z) := by
  unfold Rep.Provider_wrap
  simp only [id,Closing.Tree_andT_val,isNat_eval,Rep_E_eq_M,Rep_E_conj_M]
  rfl

theorem build_val (g : Rep u f) (p : Rep u v) (r : Rep u c) (z : M) :
    at1 (g.Matrix_build (p.pair r)).out.pr z = build (at1 g.out.pr z) (at1 p.out.pr z) (at1 r.out.pr z) := by
  rw [Rep.Matrix_build,Static.FmRec.applyAt,Rep_ofCode_M,Rep_pair_M,Rep_pair_M]; rfl

theorem wrap_ok (x y t C : M) (h : memM (sPosM (eqAt Z x y)) C = O)
    (ok : treeCheckM t (unpack x y C) = O) : treeCheckM (wrap x y t) C = O := by
  rw [eqAt,eq_nat] at h
  apply check_split h
  apply check_split (memM_cons_tail (inside ..))
  exact ok

theorem view_scopes {flag : X → Bool} {d : X → List Cell} {e : X → List E} {j : X → List Slot}
    {r : X → Static.Scope} (g : Rep u flag) (b : Rep u l) (h : Rep u r) (m : Rep u d)
    (n : Rep u e) (k : Rep u j) (z : M) :
    let v := at1 (g.View_mk b h m n k).out.pr z
    lscope v = at1 b.out.pr z ∧ rscope v = at1 h.out.pr z := by
  simp only [Rep.View_mk,Rep_pair_M,lscope,rscope,fstPair,sndPair,and_self]

theorem hold_val (p : Rep u l) (q : Rep u s) (x : Rep u a) (z : M) :
    at1 (p.Scope_hold q x).out.pr z = held (at1 q.out.pr z) (at1 x.out.pr z) (at1 p.out.pr z) := by
  rw [Rep.Scope_hold,Rep_cons_M,Rep_pair_M]; rfl

theorem low_views (p : Rep u l) (q : Rep u k) (r : Rep u c)
    (x : Rep u a) (w : Rep u y) (z : M) :
    let v := at1 (p.Matrix_change q r x w (x.Provider_unpack w r)).out.pr z
    lscope v = held Z (at1 x.out.pr z) (at1 p.out.pr z) ∧
    rscope v = held Z (at1 w.out.pr z) (at1 p.out.pr z) := by
  have nat0 : at1 (Rep.sortNat (u:=u)).out.pr z = Z := by
    simp only [Rep.sortNat,Calc_K_M,lit_zero]
  simp only [Rep.Matrix_change,id]
  rw [← nat0]
  apply And.intro
  · exact (view_scopes _ _ _ _ _ _ z).1.trans (hold_val p Rep.sortNat x z)
  · exact (view_scopes _ _ _ _ _ _ z).2.trans (hold_val p Rep.sortNat w z)

theorem high_views (p : Rep u l) (q : Rep u k) (g : Rep u s)
    (x : Rep u a) (w : Rep u y) (z j : M) (hs : at1 g.out.pr z = S j) :
    let v := at1 (p.Matrix_beginSet q g.Static_below x w).out.pr z
    lscope v = held (S j) (at1 x.out.pr z) (at1 p.out.pr z) ∧
    rscope v = held (S j) (at1 w.out.pr z) (at1 p.out.pr z) := by
  simp only [Rep.Matrix_beginSet,id]
  rw [← SetRefl.below_val _ _ _ hs]
  apply And.intro
  · exact (view_scopes _ _ _ _ _ _ z).1.trans (hold_val p g.Static_below.sortSet x z)
  · exact (view_scopes _ _ _ _ _ _ z).2.trans (hold_val p g.Static_below.sortSet w z)

#print axioms low_views
#print axioms high_views
#print axioms wrap_ok
end StockSponsor.PRA.Delayed.Covariance
