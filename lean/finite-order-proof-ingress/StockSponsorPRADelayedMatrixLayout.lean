import StockSponsorPRADelayedMatrixLowStart
/-!
**Search terms** · induction | EqSubst | arithmetic matrix | source basis | linked numeral | ignored layout offset
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
namespace StockSponsor.PRA.Delayed.Covariance
open Aperture.Bridge (PR)
open Aperture.PRA
open Anchored (mapAtM mapAt_length mapAt_lookup)
open StockModelOrderedCat (size size_cons size_zero)
open StockIndexedUnifiedPRScaffold (lookupPR)
open StockIndexedUnifiedPRRawPaintRows (mapVec)
open Static (Rep Pack code)
open Z3Source (SortTy Ctx)
open StockNatMatrixCov (GuardCell)
open Numeric (readName read_eval getD_val)
variable {M : Type} [Ops M] [Model M]
variable {X A B : Type} {u : X → Nat} {l : X → Static.Scope} {r : X → RichGentzen.Br}
variable {c : X → Ctx} {n : X → Nat}
attribute [local instance] Classical.propDecidable

open Linked (Keeps)
variable {gs : X → List GuardCell}

open Numeric
open RichGentzen (E)
open Roster (Visible)
variable {m n' : X → E} {t : X → SortTy}

open Linked (Terms planSource decode_hit planCell planName variablePR variable_val lookup_hit
  pairTree planLink bounded_describe descriptor read_value depth_rec)
open StockIndexedSourcePRScope (natPR)
open StockNatMatrixCov (NumPlan Basis Cell NatPair)
open Z3Source (NumTm)
open RichGentzen (Line Br)
open Static.Matrix (View)
open StockModelEmptyGuardRoster (binary_m)
variable {v : X → View} {flag : X → Bool} {num : X → NumTm} {plan : X → NumPlan}

def Access (b w i : M) :=
  let a := readName b Z i
  let q := F (G w)
  let r := G (G w)
  at2 lookupPR i q = S a ∧ i <ₚ size r ∧
    F (valAtM i r) = a ∧ G (G (valAtM i r)) = lnReflM a

theorem access_link (q : Rep u plan) (z b i : M) (h : Access b (at1 q.out.pr z) i) :
    at2 (planSource q) i z = at2 variablePR i b := by
  obtain ⟨hit,lt,l,r⟩ := h
  have dec := decode_hit q i z _ hit
  have val : at1 (planCell q).out.pr (pairN i z) = valAtM i (G (G (at1 q.out.pr z))) := by
    unfold planCell
    apply getD_val
    rw [Rep.get?,Calc_combine_M,Rep.nat,item_rep,param_rep,Rep.NumPlan_layout,
      Rep_second_M,Rep_second_M]
    exact lookup_hit lt
  unfold planSource Rep.Term_old Rep.Basis_atSource Rep.Basis_toTarget
  rw [binary_m,args3_M,dec,Rep_first_M,Rep_second_M,Rep_second_M,variable_val]
  unfold Rep.fromBasis
  rw [val,l,r]

theorem plan_link (q : Rep u plan) (z b t : M) (e : F (at1 q.out.pr z) = t)
    (h : ∀ i, i <ₚ at1 natPR t → Access b (at1 q.out.pr z) i) :
    at1 q.Provider_link.out.pr z = at2 descriptor t b := by
  rw [planLink,e]
  exact bounded_describe _ _ _ _ (fun i lt => access_link q z b i (h i lt)) _ (leR _)

def SourceSide (a b : M) := F a = b ∧ F (G a) = b ∧ G (G (G a)) = lnReflM b

theorem basis_side (p : Rep u v) (r : Rep u flag) (x i : M)
    (lt : i <ₚ size (cells (at1 p.out.pr x))) :
    let c := valAtM i (cells (at1 p.out.pr x))
    valAtM i (at1 (p.Matrix_basis r).out.pr x) =
      if at1 r.out.pr x = Z then F c else F (G c) := by
  intro c
  rw [Rep.Matrix_basis,tab_at]
  · unfold Rep.ifBit
    rw [Calc_change_M,Calc_pick_M,param_rep,Calc_K_M,lit_zero]
    simp only [Rep.Cell_l,Rep.Cell_r,Rep.fieldsCell,Rep_first_M,Rep_second_M,item_rep]
    unfold Rep.View_cells Rep.fieldsView
    rw [Rep_first_M,Rep_second_M,Rep_second_M,Rep_second_M]
    rfl
  unfold Rep.View_cells Rep.fieldsView
  rw [Rep_first_M,Rep_second_M,Rep_second_M,Rep_second_M]
  exact lt

theorem basis_size (p : Rep u v) (r : Rep u flag) (x : M) :
    size (at1 (p.Matrix_basis r).out.pr x) = size (cells (at1 p.out.pr x)) := by
  rw [Rep.Matrix_basis,tab_size]
  unfold Rep.View_cells Rep.fieldsView
  rw [Rep_first_M,Rep_second_M,Rep_second_M,Rep_second_M]
  rfl

theorem access_at (p : Rep u v) (g : Rep u r) (f : Rep u num) (r : Rep u flag)
    (x b i : M) (lt : i <ₚ size (cells (at1 p.out.pr x)))
    (ok : SourceSide (valAtM i (at1 (p.Matrix_basis r).out.pr x)) (readName b Z i)) :
    Access b (at1 (p.Matrix_plan g f r).out.pr x) i := by
  have h := lt
  rw [← basis_size p r] at h
  unfold Access Rep.Matrix_plan Rep.NumPlan_mk
  rw [Rep_pair_M,Rep_pair_M,sndPair,fstPair,sndPair]
  dsimp only
  rw [lookup_hit,tab_at _ _ _ _ _ h,tab_size,tab_at _ _ _ _ _ h]
  · simp only [Rep.Basis_mk,Rep_pair_M,Rep.SourceBasis_value,Rep.SourceBasis_anchor,
      Rep.SourceBasis_line,Rep.fieldsSourceBasis,Rep_first_M,Rep_second_M,item_rep,fstPair,sndPair]
    exact ⟨congrArg S ok.1,h,ok.2⟩
  rw [tab_size]; exact h

theorem basis_source {x c : M} (h : c = basis x (F (G (G c)))) : SourceSide c x := by
  rw [h]
  simp only [SourceSide,basis,fstPair,sndPair,and_self]

noncomputable def side (v r : M) := if r = Z then lscope v else rscope v

def LowDigits (v C a : M) := F v = Z ∧ ∀ i, i <ₚ at1 natPR a → Low v C Z i

def Literal (v i : M) :=
  let a := valAtM i (cells v)
  F a = basis (lhs v Z i) (F (G (G (F a)))) ∧
    F (G a) = basis (rhs v Z i) (F (G (G (F (G a)))))

theorem matrix_link (q : Rep u plan) (p : Rep u v) (g : Rep u r) (f : Rep u num) (r : Rep u flag)
    (z D : M) (eq : at1 q.out.pr z = at1 (p.Matrix_plan g f r).out.pr z)
    (h : LowDigits (at1 p.out.pr z) D (at1 f.out.pr z))
    (self : ∀ i, i <ₚ at1 natPR (at1 f.out.pr z) → Literal (at1 p.out.pr z) i) :
    at1 q.Provider_link.out.pr z =
      at2 descriptor (at1 f.out.pr z) (side (at1 p.out.pr z) (at1 r.out.pr z)) := by
  apply plan_link
  · rw [eq,Rep.Matrix_plan,Rep.NumPlan_mk,Rep_pair_M,fstPair]
  intro i lt
  rw [eq]
  obtain ⟨bound,cell⟩ := (h.2 _ lt h.1).1 rfl
  apply access_at _ _ _ _ _ _ _ bound
  rw [basis_side _ _ _ _ bound,side]
  split
  · exact basis_source (self i lt).1
  exact basis_source (self i lt).2

#print axioms access_link
#print axioms access_at
#print axioms matrix_link
end StockSponsor.PRA.Delayed.Covariance
