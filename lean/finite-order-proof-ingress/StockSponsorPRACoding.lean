import OriginalSeedRecoder.Arithmetic.PRALoop
import SourceProofTransport.Indexed.StockIndexedUnifiedPRArithmetic

/-!
**Search terms** · arbitrary PRA model | coding equations | list lookup |
node3 field extraction | iteratePR | ltIf | eqIf | nonstandard arithmetic

Elementary PR equations in arbitrary PRA models `[Ops M] [Model M]` for
the coding, order, list/node extraction, and iteration primitives used by
the new source-to-numerical Stock compiler and comparator.
-/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.PRA
open Aperture.Bridge (PR)
open Aperture.Code (one two inc pred chooseZero add sub eqIf ltIf pair first second)
open Aperture.PRA
open StockIndexedUnifiedPRScaffold (tailPR headPR dropPR lookupPR valuePR iteratePR)
open StockIndexedUnifiedPRPaint (pushPR)
open StockIndexedUnifiedPRPaintThin (vector2 vector3 node2 node3)
open StockIndexedUnifiedPRArithmetic (field matchTag)

variable {M : Type} [Ops M] [Model M] {k : Nat}

theorem zeroNeOne : (Z : M) ≠ O := Ne.symm (Equations.nz Z)

theorem oneNeZero : (O : M) ≠ Z := Equations.nz Z

omit [Model M] in
theorem lit_zero : (lit 0 : M) = Z := rfl

omit [Model M] in
theorem lit_one : (lit 1 : M) = O := rfl

omit [Model M] in
theorem lit_succ (n : Nat) : (lit (n + 1) : M) = S (lit n) := rfl

theorem lit_ne_zero (n : Nat) : (lit (n + 1) : M) ≠ Z := Equations.nz (lit n)

theorem lit_inj {a b : Nat} (h : (lit a : M) = lit b) : a = b := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => rfl
    | succ b => exact False.elim (Equations.nz (lit b) h.symm)
  | succ a ih =>
    cases b with
    | zero => exact False.elim (Equations.nz (lit a) h)
    | succ b => exact congrArg Nat.succ (ih (Equations.inj _ _ h))

theorem lit_ne {a b : Nat} (h : a ≠ b) : (lit a : M) ≠ lit b :=
  fun e => h (lit_inj e)

theorem paintConstE (a : Nat) (v : Fin k → M) :
    eval (StockIndexedUnifiedPRPaintThin.constant a) v = lit a := by
  induction a with
  | zero => exact Equations.zero v
  | succ a ih =>
    change eval (inc (StockIndexedUnifiedPRPaintThin.constant a)) v = S (lit a)
    rw [incE, ih]

theorem leOrLt (x y : M) : x ≤ₚ y ∨ y <ₚ x := by
  by_cases h : x ⊖ₚ y = Z
  · exact .inl h
  · have e := addBack x y h
    rw [← pos h, addSucc, addComm, ← addSucc] at e
    exact .inr (show S y ≤ₚ x from e ▸ leParts (S y) (P (x ⊖ₚ y)))

theorem succSubSelf (x : M) : S x ⊖ₚ x = O := by
  have e : O ⊕ₚ x = S x := by rw [O, addSucc, addZero]
  rw [← e, cancelRight]

theorem ltIfE (x y u v : PR k) (a : Fin k → M) :
    eval (ltIf x y u v) a = cond (eval y a ⊖ₚ eval x a) (eval v a) (eval u a) := by
  rw [ltIf, chooseE, subE]

theorem ltIfTrue (x y u v : PR k) (a : Fin k → M) (h : eval x a <ₚ eval y a) :
    eval (ltIf x y u v) a = eval u a := by
  rw [ltIfE, ltDiff h, condS]

theorem ltIfFalse (x y u v : PR k) (a : Fin k → M) (h : eval y a ≤ₚ eval x a) :
    eval (ltIf x y u v) a = eval v a := by
  rw [ltIfE, show eval y a ⊖ₚ eval x a = Z from h, condZ]

theorem pushE (x xs : PR k) (a : Fin k → M) :
    eval (pushPR x xs) a = consN (eval x a) (eval xs a) := by
  rw [pushPR, incE, pairE]; rfl

def node2M (tag : Nat) (x y : M) : M :=
  consN (lit tag) (consN x (consN y Z))

def node3M (tag : Nat) (x y z : M) : M :=
  consN (lit tag) (consN x (consN y (consN z Z)))

theorem node2E (tag : Nat) (x y : PR k) (a : Fin k → M) :
    eval (node2 tag x y) a = node2M tag (eval x a) (eval y a) := by
  rw [node2, vector2, pushE, pushE, pushE, paintConstE, Equations.zero]; rfl

theorem node3E (tag : Nat) (x y z : PR k) (a : Fin k → M) :
    eval (node3 tag x y z) a = node3M tag (eval x a) (eval y a) (eval z a) := by
  rw [node3, vector3, vector2, pushE, pushE, pushE, pushE, paintConstE, Equations.zero]; rfl

theorem tailPR_eval (x : M) : at1 tailPR x = cond x Z (G (P x)) := by
  unfold at1 tailPR
  rw [chooseE, Equations.proj, Equations.zero, oneE, oneE, Equations.proj]
  rfl

theorem tailPR_Z : at1 tailPR (Z : M) = Z := by
  rw [tailPR_eval, condZ]

theorem tailPR_cons (x w : M) : at1 tailPR (consN x w) = w := by
  rw [tailPR_eval, consN, condS, predS, sndPair]

theorem headPR_eval (x : M) : at1 headPR x = cond x Z (S (F (P x))) := by
  unfold at1 headPR
  rw [chooseE, Equations.proj, Equations.zero, incE, oneE, oneE, Equations.proj]
  rfl

theorem headPR_Z : at1 headPR (Z : M) = Z := by
  rw [headPR_eval, condZ]

theorem headPR_cons (x w : M) : at1 headPR (consN x w) = S x := by
  rw [headPR_eval, consN, condS, predS, fstPair]

theorem dropPR_Z (w : M) : at2 dropPR Z w = w := by
  unfold at2 dropPR
  rw [Equations.recZ, Equations.proj]; rfl

theorem dropPR_S (i w : M) : at2 dropPR (S i) w = at1 tailPR (at2 dropPR i w) := by
  unfold at2 dropPR
  rw [Equations.recS, oneE, Equations.proj]; rfl

theorem dropPR_zero_list (i : M) : at2 dropPR i Z = Z := by
  refine Model.induction (fun t => at2 dropPR t Z = Z) (by pra_matrix) (dropPR_Z Z) ?_ i
  intro t ih
  rw [dropPR_S, ih, tailPR_Z]

theorem dropPR_S_cons (i x w : M) : at2 dropPR (S i) (consN x w) = at2 dropPR i w := by
  refine Model.induction (fun t => at2 dropPR (S t) (consN x w) = at2 dropPR t w)
    (by pra_matrix) ?_ ?_ i
  · rw [dropPR_S, dropPR_Z, tailPR_cons, dropPR_Z]
  · intro t ih
    rw [dropPR_S, ih, dropPR_S]

theorem lookupPR_eval (i w : M) : at2 lookupPR i w = at1 headPR (at2 dropPR i w) := by
  unfold at2 lookupPR
  rw [oneE, twoE, Equations.proj, Equations.proj]; rfl

theorem lookupPR_zero_list (i : M) : at2 lookupPR i Z = Z := by
  rw [lookupPR_eval, dropPR_zero_list, headPR_Z]

theorem lookupPR_Z_cons (x w : M) : at2 lookupPR Z (consN x w) = S x := by
  rw [lookupPR_eval, dropPR_Z, headPR_cons]

theorem lookupPR_S_cons (i x w : M) : at2 lookupPR (S i) (consN x w) = at2 lookupPR i w := by
  rw [lookupPR_eval, dropPR_S_cons, ← lookupPR_eval]

def fieldM (w : M) (i : Nat) : M := P (at2 lookupPR (lit i) w)

theorem valuePRE (i xs : PR k) (a : Fin k → M) :
    eval (valuePR i xs) a = P (at2 lookupPR (eval i a) (eval xs a)) := by
  rw [valuePR, oneE, twoE, predE]

theorem fieldE (w : PR k) (i : Nat) (a : Fin k → M) :
    eval (field w i) a = fieldM (eval w a) i := by
  rw [field, valuePRE, paintConstE]; rfl

theorem fieldM_Z (i : Nat) : fieldM (Z : M) i = Z := by
  rw [fieldM, lookupPR_zero_list, predZ]

theorem fieldM_cons_zero (x w : M) : fieldM (consN x w) 0 = x := by
  rw [fieldM, lit_zero, lookupPR_Z_cons, predS]

theorem fieldM_cons_succ (x w : M) (i : Nat) : fieldM (consN x w) (i + 1) = fieldM w i := by
  rw [fieldM, lit_succ, lookupPR_S_cons]; rfl

theorem fieldM_node2_0 (tag : Nat) (x y : M) : fieldM (node2M tag x y) 0 = lit tag :=
  fieldM_cons_zero _ _

theorem fieldM_node2_1 (tag : Nat) (x y : M) : fieldM (node2M tag x y) 1 = x := by
  rw [node2M, fieldM_cons_succ, fieldM_cons_zero]

theorem fieldM_node2_2 (tag : Nat) (x y : M) : fieldM (node2M tag x y) 2 = y := by
  rw [node2M, fieldM_cons_succ, fieldM_cons_succ, fieldM_cons_zero]

theorem fieldM_node3_0 (tag : Nat) (x y z : M) : fieldM (node3M tag x y z) 0 = lit tag :=
  fieldM_cons_zero _ _

theorem fieldM_node3_1 (tag : Nat) (x y z : M) : fieldM (node3M tag x y z) 1 = x := by
  rw [node3M, fieldM_cons_succ, fieldM_cons_zero]

theorem fieldM_node3_2 (tag : Nat) (x y z : M) : fieldM (node3M tag x y z) 2 = y := by
  rw [node3M, fieldM_cons_succ, fieldM_cons_succ, fieldM_cons_zero]

theorem fieldM_node3_3 (tag : Nat) (x y z : M) : fieldM (node3M tag x y z) 3 = z := by
  rw [node3M, fieldM_cons_succ, fieldM_cons_succ, fieldM_cons_succ, fieldM_cons_zero]

theorem matchTagHit (w yes no : PR k) (tag : Nat) (a : Fin k → M)
    (h : fieldM (eval w a) 0 = lit tag) :
    eval (matchTag w tag yes no) a = eval yes a := by
  rw [matchTag, eqIfSame]
  rw [fieldE, paintConstE]
  exact h

theorem matchTagMiss (w yes no : PR k) (tag : Nat) (a : Fin k → M)
    (h : fieldM (eval w a) 0 ≠ lit tag) :
    eval (matchTag w tag yes no) a = eval no a := by
  rw [matchTag, eqIfDiff]
  rw [fieldE, paintConstE]
  exact h

def iterM (step : PR 1) (n s : M) : M := at2 (iteratePR step) n s

theorem iterM_Z (step : PR 1) (s : M) : iterM step Z s = s := by
  unfold iterM at2 iteratePR
  rw [Equations.recZ, Equations.proj]; rfl

theorem iterM_S (step : PR 1) (n s : M) :
    iterM step (S n) s = at1 step (iterM step n s) := by
  unfold iterM at2 iteratePR
  rw [Equations.recS, oneE, Equations.proj]; rfl

theorem iterM_plus (step : PR 1) (i j s : M) :
    iterM step (i ⊕ₚ j) s = iterM step j (iterM step i s) := by
  refine Model.induction (fun t => iterM step (i ⊕ₚ t) s = iterM step t (iterM step i s))
    (by unfold iterM; pra_matrix) ?_ ?_ j
  · rw [addZ, iterM_Z]
  · intro t ih
    rw [addS, iterM_S, ih, iterM_S]

theorem iterM_succ_left (step : PR 1) (n s : M) :
    iterM step (S n) s = iterM step n (at1 step s) := by
  have e : O ⊕ₚ n = S n := by rw [O, addSucc, addZero]
  rw [← e, iterM_plus, O, iterM_S, iterM_Z]

theorem iterM_fixed {step : PR 1} {s : M} (h : at1 step s = s) (n : M) :
    iterM step n s = s := by
  refine Model.induction (fun t => iterM step t s = s)
    (by unfold iterM; pra_matrix) (iterM_Z step s) ?_ n
  intro t ih
  rw [iterM_S, ih, h]

#print axioms leOrLt
#print axioms dropPR_S_cons
#print axioms fieldM_node3_3
#print axioms iterM_plus
#print axioms iterM_fixed

end StockSponsor.PRA
