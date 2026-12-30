import StockSponsorPRADelayedMatrixDigit
/-!
**Search terms** · anchored induction | EqSubst | arithmetic matrix | NumFold | dependent term bound | line ends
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


variable {P : M → Prop} {C : M}

def Provides (P : M → Prop) (x t : M) := P t ∧ fieldM t 1 = x

theorem supplies (q : Rep u plan) (p : Rep u v) (g : Rep u r) (f : Rep u num) (r : Rep u flag)
    (z i : M) (eq : at1 q.out.pr z = at1 (p.Matrix_plan g f r).out.pr z)
    (h : LowDigits (at1 p.out.pr z) C (at1 f.out.pr z))
    (lt : i <ₚ at1 natPR (at1 f.out.pr z))
    (clean : Clean (at1 p.out.pr z)) (rows : Terms C P) :
    Provides P (readName (side (at1 p.out.pr z) (at1 r.out.pr z)) Z i) (at2 (planSource q) i z) := by
  let b := side (at1 p.out.pr z) (at1 r.out.pr z)
  let x := readName b Z i
  let A := valAtM i (at1 (p.Matrix_basis r).out.pr z)
  obtain ⟨bound,cell⟩ := (h.2 _ lt h.1).1 rfl
  have stable : Stable x := by
    apply stored_read
    unfold b side; split
    · exact clean.1
    exact clean.2
  have ok : BasisOK C x A := by
    unfold x b A
    rw [basis_side _ _ _ _ bound,side]
    split
    · exact cell.1
    exact cell.2.1
  have len := bound
  rw [← basis_size p r] at len
  have entry : at2 lookupPR i (F (G (at1 q.out.pr z))) = S x ∧ i <ₚ size (G (G (at1 q.out.pr z))) ∧
      F (valAtM i (G (G (at1 q.out.pr z)))) = F (G A) ∧
      G (G (valAtM i (G (G (at1 q.out.pr z))))) = G (G (G A)) := by
    rw [eq,Rep.Matrix_plan,Rep.NumPlan_mk,Rep_pair_M,Rep_pair_M,sndPair,fstPair,sndPair]
    rw [lookup_hit,tab_at _ _ _ _ _ len,tab_size,tab_at _ _ _ _ _ len]
    · simp only [Rep.Basis_mk,Rep_pair_M,Rep.SourceBasis_value,Rep.SourceBasis_anchor,
        Rep.SourceBasis_line,Rep.fieldsSourceBasis,Rep_first_M,Rep_second_M,item_rep,fstPair,sndPair]
      exact ⟨congrArg S ok.1,len,rfl,rfl⟩
    rw [tab_size]; exact len
  obtain ⟨hit,le,l,r⟩ := entry
  have dec := decode_hit q i z _ hit
  have val : at1 (planCell q).out.pr (pairN i z) = valAtM i (G (G (at1 q.out.pr z))) := by
    unfold planCell
    apply getD_val
    rw [Rep.get?,Calc_combine_M,Rep.nat,item_rep,param_rep,Rep.NumPlan_layout,
      Rep_second_M,Rep_second_M]
    exact lookup_hit le
  unfold planSource Rep.Term_old Rep.Basis_atSource Rep.Basis_toTarget
  rw [binary_m,args3_M,dec,Rep_first_M,Rep_second_M,Rep_second_M]
  unfold Rep.fromBasis
  rw [val,l,r]
  refine ⟨(rows _).mpr ⟨Equations.nz _,?_⟩,fieldM_node3_1 ..⟩
  dsimp only [termRow]
  rw [fieldM_node3_1,fieldM_node3_0,fieldM_node3_2,fieldM_node3_3]
  exact ⟨stable.1,.inl ⟨rfl,ok.2⟩⟩

theorem supplied (v : PR 2) (b z m : M) (hp : QF P) (h : Terms C P)
    (vars : ∀ i, i <ₚ m → Provides P (readName b Z i) (at2 v i z)) :
    ∀ w, at1 natPR w ≤ₚ m → Provides P (numeral b w) (at2 (describePR v) w z) := by
  unfold describePR
  apply digit_induct
  · exact .conj (qfAt hp (by pra_matrix)) (by unfold numeral number fieldM; pra_matrix)
  · intro w e lt
    rw [fold_var _ _ _ _ _ _ _ e]
    have val : numeral b w = readName b Z (fieldM w 1) := by
      by_cases nz : w = Z
      · rw [nz,num_empty,fieldM_Z]
      rw [num_step _ _ nz,ite_eq_left e]
    rw [val]; exact vars _ lt
  · intro w e
    have nz := live_num (ne_zero e)
    rw [Numeric.step_eq _ _ _ _ _ _ _ nz,ite_eq_right (ne_zero e),ite_eq_left e,
      num_step _ _ nz,ite_eq_right (ne_zero e),ite_eq_left e]
    exact ⟨h.zero,zero_val⟩
  · intro w e l
    have f : fieldM w 0 ≠ lit 1 := by rw [e,ne_eq,StockStackGo.lit_eq]; decide
    have nz := live_num (ne_zero e)
    rw [Numeric.step_eq _ _ _ _ _ _ _ nz,ite_eq_right (ne_zero e),ite_eq_right f,ite_eq_left e,
      num_step _ _ nz,ite_eq_right (ne_zero e),ite_eq_right f,ite_eq_left e]
    exact ⟨h.next l.1,by rw [next_val,l.2]⟩
  intro w e f g l r
  rw [Numeric.step_eq _ _ _ _ _ _ _ (live_num e),ite_eq_right e,ite_eq_right f,ite_eq_right g,
    num_step _ _ (live_num e),ite_eq_right e,ite_eq_right f,ite_eq_right g]
  split
  · exact ⟨h.add l.1 r.1,by rw [add_val,l.2,r.2]⟩
  exact ⟨h.mul l.1 r.1,by rw [mul_val,l.2,r.2]⟩

theorem matrix_supply (q : Rep u plan) (p : Rep u v) (g : Rep u r) (f : Rep u num) (r : Rep u flag)
    (z : M) (eq : at1 q.out.pr z = at1 (p.Matrix_plan g f r).out.pr z)
    (h : LowDigits (at1 p.out.pr z) C (at1 f.out.pr z))
    (clean : Clean (at1 p.out.pr z)) (hp : QF P) (rows : Terms C P) :
    Provides P (numeral (side (at1 p.out.pr z) (at1 r.out.pr z)) (at1 f.out.pr z))
      (at1 q.Provider_link.out.pr z) := by
  rw [planLink,eq,Rep.Matrix_plan,Rep.NumPlan_mk,Rep_pair_M,fstPair]
  exact supplied _ _ _ _ hp rows (fun i lt => supplies _ _ _ _ _ _ i eq h lt clean rows) _ (leR _)

#print axioms supplies
#print axioms supplied
#print axioms matrix_supply
end StockSponsor.PRA.Delayed.Covariance
