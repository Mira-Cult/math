import StockSponsorPRADelayedMatrixWire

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

def low (p : Rep u l) (q : Rep u k) (r : Rep u c) (x : Rep u a) (w : Rep u y) :=
  p.Matrix_change q r x w (x.Provider_unpack w r)

def high (p : Rep u l) (q : Rep u k) (g : Rep u s) (x : Rep u a) (w : Rep u y) :=
  p.Matrix_beginSet q g.Static_below x w

noncomputable def choose (p : Rep u l) (q : Rep u k) (g : Rep u s) (r : Rep u c)
    (x : Rep u a) (w : Rep u y) (z : M) :=
  if at1 g.out.pr z = Z then at1 (low p q r x w).out.pr z
  else at1 (high p q g x w).out.pr z

noncomputable def frame (s x y C : M) := if s = Z then unpack x y C else C

theorem branch (p : Rep u l) (q : Rep u k) (g : Rep u s) (r : Rep u c)
    (h : Rep u m) (j : Rep u n) (b : Rep u f) (z : M) :
    let x := p.Scope_term h
    let y := p.Scope_term j
    let X := at1 x.out.pr z
    let Y := at1 y.out.pr z
    let v := choose p q g r x y z
    let D := frame (at1 g.out.pr z) X Y (at1 r.out.pr z)
    let t := build (at1 b.out.pr z) v D
    at1 (p.Provider_subst q g h j b r).out.pr z =
      if at1 g.out.pr z = Z then wrap X Y t else t := by
  intro x y X Y v D t
  let nat := Rep.sortNat (u:=u)
  let U := x.Provider_unpack y r
  let lo := x.Provider_wrap y (b.Matrix_build ((low p q r x y).pair U))
  let hi := b.Matrix_build ((high p q g x y).pair r)
  change at1 (g.out.pick nat.out lo.out hi.out).pr z = _
  have nat0 : at1 nat.out.pr z = Z := by simp only [nat,Rep.sortNat,Calc_K_M,lit_zero]
  rw [Calc_pick_M,nat0]
  simp only [t,v,D,choose,frame,lo,hi,U,wrap_val,build_val,unpack_val,X,Y]
  split <;> rfl

theorem scopes (p : Rep u l) (q : Rep u k) (g : Rep u s) (r : Rep u c)
    (x : Rep u a) (w : Rep u y) (z : M) :
    let v := choose p q g r x w z
    lscope v = held (at1 g.out.pr z) (at1 x.out.pr z) (at1 p.out.pr z) ∧
    rscope v = held (at1 g.out.pr z) (at1 w.out.pr z) (at1 p.out.pr z) := by
  unfold choose
  by_cases e : at1 g.out.pr z = Z
  · rw [ite_eq_left e,e]
    exact low_views ..
  rw [ite_eq_right e,← pos e]
  exact high_views _ _ _ _ _ _ _ (pos e).symm

#print axioms branch
#print axioms scopes
end StockSponsor.PRA.Delayed.Covariance
