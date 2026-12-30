import StockSponsorPRADelayedMatrixDigit
/-!
**Search terms** · EqSubst | arithmetic matrix | NumFold | dependent term bound | line ends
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

open StockD4OldRootSigned (cons_lit named_lit)
open StockIndexedSourcePRScope (srcField srcTag testTag)
open StockIndexedUnifiedPRTableAt (tableAt)
open StockWordFields (const_model)
open StockLegacyInitGate (equalEval)
open Static.NumFold (step)
open Linked (termRow)

def varOp (p : Rep u v) :=
  Static.binary ((p.param Nat).Matrix_varLine (Rep.item u)).out.pr

def nextOp := (Rep.ofInput (id : Line → Line)).Line_succ.out.pr
def addOp :=
  let a := Rep.ofInput (id : Line × Line → Line × Line)
  Static.binary (a.first.Line_add a.second).out.pr
def mulOp :=
  let a := Rep.ofInput (id : Line × Line → Line × Line)
  Static.binary (a.first.Line_mul a.second).out.pr

def lines (p : Rep u v) :=
  runNum (varOp p) (code (Line.refl E.zero)) nextOp addOp mulOp

theorem lines_eval (p : Rep u v) (f : Rep u num) (x : M) :
    at1 (p.Matrix_line f).out.pr x = at2 (lines p) (at1 f.out.pr x) x := by
  unfold Rep.Matrix_line Static.NumFold.read
  rw [Calc_combine_M,Calc_input_M]
  rfl

theorem var_eval (p : Rep u v) (x i : M) (lt : i <ₚ size (cells (at1 p.out.pr x))) :
    at2 (varOp p) i x = G (G (valAtM i (cells (at1 p.out.pr x)))) := by
  rw [varOp,binary_M,Rep.Matrix_varLine,list_at,item_rep,tab_at]
  · simp only [Rep.Cell_across,Rep.fieldsCell,Rep_second_M,item_rep,Rep.View_cells,
      Rep.fieldsView,Rep_first_M,param_rep,cells]
  · simp only [Rep.View_cells,Rep.fieldsView,Rep_first_M,Rep_second_M,param_rep]
    exact lt
  rw [tab_size,item_rep]
  simp only [Rep.View_cells,Rep.fieldsView,Rep_first_M,Rep_second_M,param_rep]
  exact lt

theorem line_zero : lit (code (Line.refl E.zero)) = lnReflM (eZeroM : M) := by
  change _ = consN (lit 1) (consN (StockD4RootRoof.named E.zero) (lit 0))
  rw [named_lit,cons_lit,cons_lit]
  rfl

theorem line_s (d : M) : at1 nextOp d = lnSuccM d := by
  rw [nextOp,Rep.Line_succ,args1_M,Rep_ofInput_M]; rfl

theorem line_a (d e : M) : at2 addOp d e = lnAddM d e := by
  unfold addOp
  rw [binary_M,Rep.Line_add,args2_M,Rep_first_M,Rep_second_M,Rep_ofInput_M,fstPair,sndPair]
  rfl

theorem line_m (d e : M) : at2 mulOp d e = lnMulM d e := by
  unfold mulOp
  rw [binary_M,Rep.Line_mul,args2_M,Rep_first_M,Rep_second_M,Rep_ofInput_M,fstPair,sndPair]
  rfl

def Connect (C x y d : M) := lineCheckM d C = O ∧ lineEndsM d = pairN x y

theorem connected (p : Rep u v) (z C m : M) (h : F (at1 p.out.pr z) = Z)
    (ok : ∀ i, i <ₚ m → Low (at1 p.out.pr z) C Z i) :
    let v := at1 p.out.pr z
    ∀ w, at1 natPR w ≤ₚ m →
      Connect C (numeral (lscope v) w) (numeral (rscope v) w) (at2 (lines p) w z) := by
  intro v
  apply digit_induct
  · unfold Connect lineCheckM lineEndsM numeral number pairN tri
    pra_matrix
  · intro w e lt
    have name (b : M) : numeral b w = readName b Z (fieldM w 1) := by
      by_cases nz : w = Z
      · rw [nz,num_empty,fieldM_Z]
      rw [num_step _ _ nz,ite_eq_left e]
    obtain ⟨bound,cell⟩ := (ok _ lt h).1 rfl
    rw [lines,fold_var _ _ _ _ _ _ _ e,var_eval _ _ _ bound,name,name]
    exact cell.2.2
  · intro w e
    have f := ne_zero e
    have n := live_num f
    rw [num_step _ _ n,num_step _ _ n,lines,Numeric.step_eq _ _ _ _ _ _ _ n,
      ite_eq_right f,ite_eq_right f,ite_eq_right f,ite_eq_left e,ite_eq_left e,ite_eq_left e,line_zero]
    exact lineCheck_refl ..
  · intro w e l
    have f := ne_zero e
    have n := live_num f
    have g : fieldM w 0 ≠ lit 1 := by rw [e,ne_eq,StockStackGo.lit_eq]; decide
    rw [num_step _ _ n,num_step _ _ n,lines,Numeric.step_eq _ _ _ _ _ _ _ n]
    simp only [ite_eq_right f,ite_eq_right g,ite_eq_left e,line_s]
    obtain ⟨u,d⟩ := lineCheck_succ _ _ l.1
    rw [l.2,fstPair,sndPair] at d
    exact ⟨u,d⟩
  intro w e f g l r
  have n := live_num e
  rw [num_step _ _ n,num_step _ _ n,lines,Numeric.step_eq _ _ _ _ _ _ _ n]
  simp only [ite_eq_right e,ite_eq_right f,ite_eq_right g,line_a,line_m]
  split
  · obtain ⟨u,d⟩ := lineCheck_add _ _ _ l.1 r.1
    rw [l.2,r.2,fstPair,sndPair,fstPair,sndPair] at d
    exact ⟨u,d⟩
  obtain ⟨u,d⟩ := lineCheck_mul _ _ _ l.1 r.1
  rw [l.2,r.2,fstPair,sndPair,fstPair,sndPair] at d
  exact ⟨u,d⟩

#print axioms lines_eval
#print axioms connected
end StockSponsor.PRA.Delayed.Covariance
