import StockSponsorPRADelayedMatrixLayout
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

/-- Separate the depth calculation from the interpretation of each fold. -/
theorem digit_induct {p : M → Prop} (hp : QF p) (m : M)
    (var : ∀ w, fieldM w 0 = lit 0 → fieldM w 1 <ₚ m → p w)
    (zero : ∀ w, fieldM w 0 = lit 1 → p w)
    (succ : ∀ w, fieldM w 0 = lit 2 → p (fieldM w 1) → p w)
    (binary : ∀ w, fieldM w 0 ≠ lit 0 → fieldM w 0 ≠ lit 1 → fieldM w 0 ≠ lit 2 →
      p (fieldM w 1) → p (fieldM w 2) → p w) :
    ∀ w, at1 natPR w ≤ₚ m → p w := by
  apply strongQF
  · exact QF.imp (by unfold LEq; pra_matrix) hp
  intro x ih le
  by_cases e : fieldM x 0 = lit 0
  · rw [Key.depth_var x e] at le
    exact var x e le
  have nz : x ≠ Z := nz_of_field0_ne_zero (by rwa [lit_zero] at e)
  rw [depth_rec _ nz,ite_eq_right e] at le
  by_cases f : fieldM x 0 = lit 1
  · exact zero x f
  rw [ite_eq_right f] at le
  by_cases g : fieldM x 0 = lit 2
  · rw [ite_eq_left g] at le
    exact succ x g (ih _ (fieldM_lt_any nz 1) le)
  rw [ite_eq_right g,maxM_le_iff] at le
  exact binary x e f g (ih _ (fieldM_lt_any nz 1) le.1) (ih _ (fieldM_lt_any nz 2) le.2)

theorem fold_var (v : PR 2) (z : Nat) (s : PR 1) (a m : PR 2) (w u : M)
    (e : fieldM w 0 = lit 0) : at2 (runNum v z s a m) w u = at2 v (fieldM w 1) u := by
  by_cases h : w = Z
  · subst w
    unfold runNum
    rw [appendAt_eq]
    let tab := at2 (tableAt (step v z s a m)) Z u
    let g := push (Z : M) (push tab (push u Fin.elim0))
    have g0 : g 0 = Z := rfl
    have g2 : g 2 = u := rfl
    change eval (step v z s a m) g = _
    rw [step,testTag,equalEval,srcTag,oneE,oneE,Equations.proj,g0,fE,predE,predZ,fstZ,
      const_model,lit_zero,ite_eq_left rfl,twoE,srcField,fieldE,oneE,oneE,Equations.proj,
      Equations.proj,g0,g2,predE,gE,predZ,sndZ,fieldM_Z,fieldM_Z]
  rw [Numeric.step_eq _ _ _ _ _ _ _ h,ite_eq_left e]

theorem ne_zero {w : M} {j : Nat} (e : fieldM w 0 = lit (j+1)) :
    fieldM w 0 ≠ lit 0 := by rw [e,lit_succ,lit_zero]; exact Equations.nz _

theorem live_num {w : M} (e : fieldM w 0 ≠ lit 0) : w ≠ Z :=
  nz_of_field0_ne_zero (by rwa [lit_zero] at e)

theorem described {P : M → Prop} {C : M} (h : Terms C P) (hp : QF P) (b m : M)
    (stable : StableScope b)
    (mem : ∀ i, i <ₚ m → memM (sPosM (isNat (readName b Z i))) C = O) :
    ∀ w, at1 natPR w ≤ₚ m → P (at2 descriptor w b) := by
  unfold descriptor describePR
  apply digit_induct (qfAt hp (by pra_matrix))
  · intro w e lt
    rw [fold_var _ _ _ _ _ _ _ e,variable_val,h]
    refine ⟨Equations.nz _,?_⟩
    dsimp only [termRow]
    rw [fieldM_node3_1,fieldM_node3_0,fieldM_node3_2]
    exact ⟨(stable _ _).1,Or.inl ⟨rfl,.inl rfl,mem _ lt⟩⟩
  · intro w e
    rw [Numeric.step_eq _ _ _ _ _ _ _ (live_num (ne_zero e)),ite_eq_right (ne_zero e),ite_eq_left e]
    exact h.zero
  · intro w e l
    have f : fieldM w 0 ≠ lit 1 := by rw [e,ne_eq,StockStackGo.lit_eq]; decide
    rw [Numeric.step_eq _ _ _ _ _ _ _ (live_num (ne_zero e)),ite_eq_right (ne_zero e),
      ite_eq_right f,ite_eq_left e]
    exact h.next l
  intro w e f g l r
  rw [Numeric.step_eq _ _ _ _ _ _ _ (live_num e),ite_eq_right e,ite_eq_right f,ite_eq_right g]
  split
  · exact h.add l r
  exact h.mul l r

#print axioms digit_induct
#print axioms described
end StockSponsor.PRA.Delayed.Covariance
