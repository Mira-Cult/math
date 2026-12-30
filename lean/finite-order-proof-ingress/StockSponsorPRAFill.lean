import StockPRARawFrameRun
import StockSponsorPRAWithdraw

/-!
**Search terms** · arbitrary PRA model | course-of-values appendPR unrolling |
lenPR | selectRows | nextPR | all 13 Plan and Arg fillPR equations

Proves in every PRA model `[Ops M] [Model M]`:
1. The universal course-of-values unrolling law for `StockIndexedUnifiedPRTable.appendPR` /
   `tablePR` / `priorPR` (reusable for `lenPR`, `planPR`, `infer`, `rawBadPR`, etc.).
2. Exact equations for `lenPR` and `selectRows` (`pullPR`).
3. All four exact `nextPR` evaluation equations.
4. All 13 compositional `fillPR` substitution equations, building directly on
   `Aperture.PRA.StockRawFrameRun.fill_framed`.
-/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.PRA
open Aperture.Bridge (PR)
open Aperture.Code (one two inc pred chooseZero add sub eqIf ltIf pair first second)
open Aperture.PRA
open Aperture.PRA.StockPairRaw (cons_eta head_zero tail_zero mass mass_fit)
open Aperture.PRA.StockWordFields (field_model match_model push_model const_model tail_model head_model)
open Aperture.PRA.StockRawAppend (value_model tail_commute tail_remove app_zero app_cons)
open Aperture.PRA.StockWorkWeight (twice job job_pos fork_budget unary_budget direct_budget binding_budget)
open Aperture.PRA.StockStackScore (work)
open Aperture.PRA.StockFillFrozen (exact_at)
open Aperture.PRA.StockRawFrameGo (attach)
open Aperture.PRA.StockRawFrameRun (fill_framed)
open StockIndexedUnifiedPRScaffold (tailPR lookupPR valuePR pullPR pullStep)
open StockIndexedUnifiedPRTable (priorPR pushStep tablePR appendPR)
open StockIndexedUnifiedPRRawRoles (lenStep lenPR)
open StockIndexedUnifiedPRArithmetic (field matchTag)
open StockSponsor.Number (selectRows go act tick fillPR nextPR)

attribute [local instance] Classical.propDecidable

variable {M : Type} [Ops M] [Model M]

def node0M (tag : Nat) : M := consN (lit tag) Z
def node1M (tag : Nat) (x : M) : M := consN (lit tag) (consN x Z)
def valAtM (i g : M) : M := Aperture.PRA.head (run tailPR i g)
def selectRowsM (is g : M) : M := at2 (selectRows (.proj 0) (.proj 1)) is g

theorem node0M_ne_zero (tag : Nat) : (node0M tag : M) ≠ Z := Equations.nz _
theorem node1M_ne_zero (tag : Nat) (x : M) : node1M tag x ≠ Z := Equations.nz _
theorem node2M_ne_zero (tag : Nat) (x y : M) : node2M tag x y ≠ Z := Equations.nz _
theorem node3M_ne_zero (tag : Nat) (x y z : M) : node3M tag x y z ≠ Z := Equations.nz _

theorem fieldM_node0_0 (tag : Nat) : fieldM (node0M tag : M) 0 = lit tag := fieldM_cons_zero _ _
theorem fieldM_node1_0 (tag : Nat) (x : M) : fieldM (node1M tag x) 0 = lit tag := fieldM_cons_zero _ _
theorem fieldM_node1_1 (tag : Nat) (x : M) : fieldM (node1M tag x) 1 = x := by
  rw [node1M, fieldM_cons_succ, fieldM_cons_zero]

omit [Model M] in
theorem work_eq_node2 (x g : M) : work x g = node2M 0 x g := rfl

theorem valAtM_eq_lookup (i g : M) : valAtM i g = Aperture.PRA.P (at2 lookupPR i g) := by
  have h := value_model (M := M) (k := 2) (.proj 0) (.proj 1) (push i (push g Fin.elim0))
  unfold valuePR at h
  rw [oneE, twoE, Equations.proj, Equations.proj] at h
  exact h.symm

theorem valAtM_Z (g : M) : valAtM Z g = Aperture.PRA.head g := by
  rw [valAtM, runZ]

theorem valAtM_cons_Z (x xs : M) : valAtM Z (consN x xs) = x := by
  rw [valAtM_Z, headCons]

theorem valAtM_cons_S (i x xs : M) : valAtM (S i) (consN x xs) = valAtM i xs := by
  rw [valAtM, tail_remove, valAtM]

theorem valAtM_nil (i : M) : valAtM i Z = Z := by
  have hz : ∀ k : M, run tailPR k Z = Z := by
    refine Model.induction (fun k => run tailPR k Z = Z) (by unfold run; pra_matrix) ?_ ?_
    · rw [runZ]
    · intro k ih; rw [runS, ih, tail_model, tail_zero]
  rw [valAtM, hz i, head_zero]

/-! ### Elementary subtraction laws in arbitrary PRA models -/

theorem subSS (a b : M) : S a ⊖ₚ S b = a ⊖ₚ b := by
  refine Model.induction (fun k => S a ⊖ₚ S k = a ⊖ₚ k) (by pra_matrix) ?_ ?_ b
  · rw [subS, subZ, predS, subZ]
  · intro k ih; rw [subS (S a) (S k), ih, ← subS]

theorem sub_add_left (a b : M) : (a ⊕ₚ b) ⊖ₚ a = b := by
  refine Model.induction (fun k => (k ⊕ₚ b) ⊖ₚ k = b) (by pra_matrix) ?_ ?_ a
  · rw [addZero, subZ]
  · intro k ih; rw [addSucc, subSS, ih]

theorem sub_pred_of_lt {i w : M} (h : S i ≤ₚ w) : w ⊖ₚ i = S (w ⊖ₚ S i) := by
  have hi : S i ⊕ₚ (w ⊖ₚ S i) = w := invSub (S i) w h
  conv => lhs; rw [← hi, addSucc, ← addS]
  exact sub_add_left i (S (w ⊖ₚ S i))

/-! ### Universal course-of-values `tablePR` / `appendPR` unrolling in every PRA model -/

theorem tablePR_Z (step : PR 2) : at1 (tablePR step) (Z : M) = Z := by
  unfold at1 tablePR
  rw [Equations.recZ, Equations.zero]

theorem appendPR_eq (step : PR 2) (n : M) :
    at1 (appendPR step) n = at2 step n (at1 (tablePR step) n) := by
  unfold at1 at2 appendPR
  rw [twoE, oneE, Equations.proj]
  rfl

theorem tablePR_S (step : PR 2) (n : M) :
    at1 (tablePR step) (S n) = consN (at1 (appendPR step) n) (at1 (tablePR step) n) := by
  unfold at1 tablePR
  rw [Equations.recS]
  unfold pushStep
  rw [push_model, twoE, Equations.proj, Equations.proj]
  exact congrArg (fun v => consN v (at1 (tablePR step) n)) (appendPR_eq step n).symm

theorem tablePR_drop (step : PR 2) (j d : M) :
    run tailPR d (at1 (tablePR step) (S (j ⊕ₚ d))) =
      consN (at1 (appendPR step) j) (at1 (tablePR step) j) := by
  refine Model.induction (fun k =>
    run tailPR k (at1 (tablePR step) (S (j ⊕ₚ k))) =
      consN (at1 (appendPR step) j) (at1 (tablePR step) j))
    (by unfold run; pra_matrix) ?_ ?_ d
  · rw [addZ, runZ, tablePR_S]
  · intro k ih
    rw [addS, tablePR_S, tail_remove]
    exact ih

theorem priorM_tableM (step : PR 2) {j n : M} (hlt : j <ₚ n) :
    valAtM (n ⊖ₚ S j) (at1 (tablePR step) n) = at1 (appendPR step) j := by
  have hi : S j ⊕ₚ (n ⊖ₚ S j) = n := invSub (S j) n hlt
  have hs : S (j ⊕ₚ (n ⊖ₚ S j)) = n := by rw [← addSucc]; exact hi
  rw [valAtM]
  conv => lhs; arg 1; arg 3; rw [← hs]
  rw [tablePR_drop, headCons]

theorem priorE {k : Nat} (here child table : PR k) (a : Fin k → M) :
    eval (priorPR here child table) a =
      valAtM (eval here a ⊖ₚ S (eval child a)) (eval table a) := by
  unfold priorPR
  rw [value_model, subE, incE]
  rfl

/-! ### Exact `lenPR` and `selectRows` equations in arbitrary PRA models -/

theorem lenPR_Z : at1 lenPR (Z : M) = Z := by
  rw [lenPR, appendPR_eq]
  let tb : M := at1 (tablePR lenStep) Z
  change at2 lenStep Z tb = Z
  unfold at2 lenStep
  rw [chooseE, Equations.proj]
  have hp0 : push (Z : M) (push tb Fin.elim0) 0 = Z := rfl
  rw [hp0, condZ, Equations.zero]

theorem lenPR_cons (x xs : M) : at1 lenPR (consN x xs) = S (at1 lenPR xs) := by
  rw [lenPR, appendPR_eq]
  let tb : M := at1 (tablePR lenStep) (consN x xs)
  change at2 lenStep (consN x xs) tb = S (at1 lenPR xs)
  unfold at2 lenStep
  have hp0 : push (consN x xs) (push tb Fin.elim0) 0 = consN x xs := rfl
  have hp1 : push (consN x xs) (push tb Fin.elim0) 1 = tb := rfl
  have hnz : consN x xs ≠ Z := Equations.nz _
  rw [chooseE, Equations.proj, hp0, condNZ hnz, incE, priorE,
    oneE, oneE, Equations.proj, Equations.proj, hp0, hp1, predE, gE]
  have ht : G (Aperture.PRA.P (consN x xs)) = xs := by rw [consN, predS, sndPair]
  rw [ht]
  have hlt : xs <ₚ consN x xs := by
    change S xs ≤ₚ S (pairN x xs)
    exact leSucc (sndSmall x xs)
  exact congrArg S (priorM_tableM lenStep hlt)

def pullM (i w r g : M) : M :=
  eval pullPR (push i (push w (push r (push g Fin.elim0))))

theorem pullM_Z (w r g : M) : pullM Z w r g = Z := by
  unfold pullM pullPR
  rw [Equations.recZ, Equations.zero]

theorem pullM_S (i w r g : M) :
    pullM (S i) w r g = consN (valAtM (valAtM (w ⊖ₚ S i) r) g) (pullM i w r g) := by
  unfold pullM pullPR
  rw [Equations.recS]
  unfold pullStep
  rw [incE, pairE, value_model, value_model, subE, incE, Equations.proj, Equations.proj,
    Equations.proj, Equations.proj, Equations.proj]
  rfl

omit [Model M] in
private theorem pullM_term (w r g : M) : Term (fun k : M => pullM k w r g) := by
  unfold pullM
  apply Term.call (f := pullPR)
  intro j
  refine Fin.cases Term.arg (fun j1 => Fin.cases (Term.par w) (fun j2 =>
    Fin.cases (Term.par r) (fun j3 => Fin.cases (Term.par g) (fun j4 => Fin.elim0 j4) j3) j2) j1) j

theorem pullM_shift (w x r g i : M) (hle : i ≤ₚ w) :
    pullM i (S w) (consN x r) g = pullM i w r g := by
  refine Model.induction (fun k => k ≤ₚ w → pullM k (S w) (consN x r) g = pullM k w r g)
    (QF.imp (by unfold LEq; pra_matrix) (QF.eq (pullM_term _ _ _) (pullM_term _ _ _))) ?_ ?_ i hle
  · intro _; rw [pullM_Z, pullM_Z]
  · intro k ih hSk
    have hk : k ≤ₚ w := leTrans (leStep k) hSk
    rw [pullM_S, pullM_S, ih hk, subSS, sub_pred_of_lt hSk, valAtM_cons_S]

theorem selectRowsM_eq (r g : M) :
    selectRowsM r g = pullM (at1 lenPR r) (at1 lenPR r) r g := by
  unfold selectRowsM at2 selectRows pullM StockIndexedSourcePRSubst.four
  rw [Equations.comp]
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun l => Fin.cases ?_ (fun m => Fin.cases ?_ (fun q => Fin.elim0 q) m) l) j) i
  · simp only [Fin.cases_zero, oneE, Equations.proj, push]
  · simp only [Fin.cases_zero, Fin.cases_succ, oneE, Equations.proj, push]
  · simp only [Fin.cases_zero, Fin.cases_succ, Equations.proj, push]
  · simp only [Fin.cases_succ, Equations.proj]; rfl

theorem selectRowsM_Z (g : M) : selectRowsM Z g = Z := by
  rw [selectRowsM_eq, lenPR_Z, pullM_Z]

theorem selectRowsM_cons (x r g : M) :
    selectRowsM (consN x r) g = consN (valAtM x g) (selectRowsM r g) := by
  rw [selectRowsM_eq, lenPR_cons, pullM_S, subSelf, valAtM_cons_Z,
    pullM_shift (at1 lenPR r) x r g (at1 lenPR r) (leR _), selectRowsM_eq]

theorem selectRowsE {k : Nat} (r g : PR k) (a : Fin k → M) :
    eval (selectRows r g) a = selectRowsM (eval r a) (eval g a) := by
  rw [selectRowsM_eq]
  unfold selectRows pullM StockIndexedSourcePRSubst.four
  rw [Equations.comp]
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun l => Fin.cases ?_ (fun m => Fin.cases ?_ (fun q => Fin.elim0 q) m) l) j) i
  · simp only [Fin.cases_zero, oneE, push]
  · simp only [Fin.cases_zero, Fin.cases_succ, oneE, push]
  · simp only [Fin.cases_zero, Fin.cases_succ, push]
  · simp only [Fin.cases_succ]; rfl

/-! ### Exact `nextPR` equations in arbitrary PRA models -/

theorem nextPR_cap (b : M) : at1 nextPR (node1M 1 b) = S b := by
  unfold at1 nextPR
  rw [matchTagHit _ _ _ 1 _ (by rw [Equations.proj]; exact fieldM_node1_0 1 b)]
  rw [incE, fieldE, Equations.proj]
  exact congrArg S (fieldM_node1_1 1 b)

theorem nextPR_both (flag a b : M) :
    at1 nextPR (node3M 2 flag a b) = S (Aperture.PRA.cond flag a b) := by
  unfold at1 nextPR
  rw [matchTagMiss _ _ _ 1 _ (by rw [Equations.proj]; change fieldM (node3M 2 flag a b) 0 ≠ lit 1; rw [fieldM_node3_0]; exact lit_ne (by decide))]
  rw [matchTagHit _ _ _ 2 _ (by rw [Equations.proj]; exact fieldM_node3_0 2 flag a b)]
  rw [incE, chooseE, fieldE, fieldE, fieldE, Equations.proj]
  change S (Aperture.PRA.cond (fieldM (node3M 2 flag a b) 1) (fieldM (node3M 2 flag a b) 2) (fieldM (node3M 2 flag a b) 3)) = _
  rw [fieldM_node3_1, fieldM_node3_2, fieldM_node3_3]

theorem nextPR_both_Z (a b : M) : at1 nextPR (node3M 2 Z a b) = S a := by
  rw [nextPR_both, condZ]

theorem nextPR_both_NZ {flag : M} (h : flag ≠ Z) (a b : M) :
    at1 nextPR (node3M 2 flag a b) = S b := by
  rw [nextPR_both, condNZ h]

theorem nextPR_apply_fn (p g x : M) :
    at1 nextPR (node2M 3 (node2M 2 p g) x) = S (at2 fillPR p (consN x g)) := by
  unfold at1 nextPR
  rw [matchTagMiss _ _ _ 1 _ (by rw [Equations.proj]; change fieldM (node2M 3 _ _) 0 ≠ lit 1; rw [fieldM_node2_0]; exact lit_ne (by decide))]
  rw [matchTagMiss _ _ _ 2 _ (by rw [Equations.proj]; change fieldM (node2M 3 _ _) 0 ≠ lit 2; rw [fieldM_node2_0]; exact lit_ne (by decide))]
  rw [matchTagHit _ _ _ 3 _ (by rw [Equations.proj]; exact fieldM_node2_0 3 _ _)]
  rw [matchTagHit _ _ _ 2 _ (by rw [fieldE, Equations.proj]; change fieldM (fieldM (node2M 3 (node2M 2 p g) x) 1) 0 = lit 2; rw [fieldM_node2_1, fieldM_node2_0])]
  rw [incE, twoE, fieldE, fieldE, pushE, fieldE, fieldE, fieldE, Equations.proj]
  change S (at2 fillPR (fieldM (fieldM (node2M 3 (node2M 2 p g) x) 1) 1)
    (consN (fieldM (node2M 3 (node2M 2 p g) x) 2) (fieldM (fieldM (node2M 3 (node2M 2 p g) x) 1) 2))) = _
  rw [fieldM_node2_1, fieldM_node2_2, fieldM_node2_1, fieldM_node2_2]

/-! ### Exact one-step `go`, `act`, `tick`, and `tick_sub` from `StockRawFrameRun.fill_framed` -/

noncomputable def goM (x g r d : M) : M :=
  let t := fieldM x 0
  let a := fieldM x 1
  let b := fieldM x 2
  let c := fieldM x 3
  let u := fieldM g 0
  let ab := consN (fieldM u 1) (consN (fieldM u 2) (at1 tailPR g))
  if t = lit 0 then pairN r (consN (valAtM a g) d)
  else if t = lit 1 then pairN r (consN Z d)
  else if t = lit 2 then pairN (consN (work a g) (consN (work b g) (consN (node0M 1) r))) d
  else if t = lit 3 then pairN r (consN (node2M 2 a g) d)
  else if t = lit 4 then pairN (consN (work b g) (consN (node1M 2 a) r)) d
  else if t = lit 5 then pairN (consN (work b g) (consN (work c g) (consN (node1M 3 a) r))) d
  else if t = lit 6 then pairN r (consN Z d)
  else if t = lit 7 then pairN (consN (work a g) (consN (node0M 4) r)) d
  else if t = lit 8 then pairN (consN (work b g) (consN (work c g) (consN (node1M 5 a) r))) d
  else if t = lit 9 then pairN (consN (work a g) (consN (work b g) (consN (node0M 6) r))) d
  else if t = lit 10 then pairN (consN (work a g) (consN (node2M 7 b g) r)) d
  else if t = lit 11 then pairN (consN (work b (selectRowsM a g)) r) d
  else if fieldM u 0 = lit 1 then pairN (consN (work a ab) r) d
  else pairN r (consN Z d)

noncomputable def actM (w r d : M) : M :=
  let t := fieldM w 0
  let y := fieldM d 0
  let x := fieldM d 1
  let s := at1 tailPR d
  let tl := at1 tailPR s
  if t = lit 0 then goM (fieldM w 1) (fieldM w 2) r d
  else if t = lit 1 then pairN r (consN (node2M 1 x y) tl)
  else if t = lit 2 then pairN r (consN (node2M 2 (fieldM w 1) (consN y Z)) s)
  else if t = lit 3 then pairN r (consN (node2M 2 (fieldM w 1) (consN x (consN y Z))) tl)
  else if t = lit 4 then pairN r (consN (node1M 1 y) s)
  else if t = lit 5 then pairN r (consN (node3M 2 (fieldM w 1) x y) tl)
  else if t = lit 6 then pairN r (consN (node2M 3 x y) tl)
  else pairN (consN (work (fieldM w 1) (consN y (fieldM w 2))) r) s

private theorem matchTagIte {k : Nat} (w yes no : PR k) (tag : Nat) (a : Fin k → M) :
    eval (matchTag w tag yes no) a =
      if fieldM (eval w a) 0 = lit tag then eval yes a else eval no a := by
  by_cases h : fieldM (eval w a) 0 = lit tag
  · rw [matchTagHit w yes no tag a h, ite_eq_left h]
  · rw [matchTagMiss w yes no tag a h, ite_eq_right h]

private theorem unaryNode1E {k : Nat} (tag : Nat) (x : PR k) (a : Fin k → M) :
    eval (StockIndexedUnifiedPRArithmetic.unary tag x) a = node1M tag (eval x a) := by
  rw [StockIndexedUnifiedPRArithmetic.unary, pushE, pushE, paintConstE, Equations.zero]; rfl

theorem goE {k : Nat} (x g r d : PR k) (a : Fin k → M) :
    eval (go x g r d) a = goM (eval x a) (eval g a) (eval r a) (eval d a) := by
  unfold go goM
  simp only [matchTagIte, pairE, pushE, node2E, unaryNode1E, paintConstE, value_model, fieldE,
    selectRowsE, oneE, Equations.zero]
  rfl

theorem actE {k : Nat} (w r d : PR k) (a : Fin k → M) :
    eval (act w r d) a = actM (eval w a) (eval r a) (eval d a) := by
  unfold act actM
  simp only [matchTagIte, goE, pairE, pushE, node2E, node3E, unaryNode1E, fieldE, oneE,
    Equations.zero]
  rfl

theorem tick_cons (w r d : M) :
    at1 tick (pairN (consN w r) d) = actM w r d := by
  unfold at1 tick
  rw [chooseE, oneE, Equations.proj, fE]
  simp only [push, Fin.cases_zero, fstPair]
  rw [consN, condS, actE, fieldE, oneE, oneE, oneE, oneE, Equations.proj, fE, gE]
  simp only [push, Fin.cases_zero, fstPair, sndPair]
  change actM (fieldM (consN w r) 0) (at1 tailPR (consN w r)) d = actM w r d
  rw [fieldM_cons_zero, tailPR_cons]

theorem tick_sub {x : M} (nz : x ≠ Z) (g w d : M) :
    ∃ t : M, t ≤ₚ x ⊕ₚ x ∧
      run tick t (pairN (consN (work x g) w) d) =
        pairN w (consN (at2 fillPR x g) d) := by
  have h := fill_framed x g w d nz
  refine ⟨_, h.1, ?_⟩
  have ha : attach (StockFillFrozen.start x g) w d = pairN (consN (work x g) w) d := by
    rw [attach, StockFillFrozen.start, fstPair, sndPair, app_cons, app_zero, app_zero]
  rw [← ha]
  exact h.2

/-! ### All 13 compositional `fillPR` equations in arbitrary PRA models -/

private theorem two_le_of_pos {x : M} (h : x ≠ Z) : lit 2 ≤ₚ x ⊕ₚ x := by
  have hx : O ≤ₚ x := by rw [← pos h, O]; exact leSucc (leZ _)
  have h2 : (lit 2 : M) = O ⊕ₚ O := by rw [O, addS, addZ]; rfl
  rw [h2]
  exact leTrans (leAddRight hx O) (leAddLeft x hx)

private theorem lit_two_le {tag : Nat} (ht : 2 ≤ tag) : (lit 2 : M) ≤ₚ lit tag := by
  have aux : ∀ n : Nat, (lit 2 : M) ≤ₚ lit (n + 2) := by
    intro n; induction n with
    | zero => exact leR _
    | succ n ih => exact leTrans ih (leStep _)
  have heq : tag = (tag - 2) + 2 := by omega
  rw [heq]; exact aux (tag - 2)

private theorem two_add_eq_SS (u : M) : lit 2 ⊕ₚ u = S (S u) := by
  change S (S Z) ⊕ₚ u = S (S u)
  rw [addSucc, addSucc, addZero]

private theorem node2_SS {tag : Nat} (ht : 2 ≤ tag) (a b : M) :
    S (S (a ⊕ₚ b)) ≤ₚ node2M tag a b := by
  have h := mass_fit 3 (node2M tag a b)
  simp only [mass, node2M, headCons, tailCons, addZ] at h
  rw [← two_add_eq_SS]
  exact leTrans (leAddRight (lit_two_le ht) (a ⊕ₚ b)) h

private theorem node3_SS {tag : Nat} (ht : 2 ≤ tag) (a b c : M) :
    S (S (b ⊕ₚ c)) ≤ₚ node3M tag a b c := by
  have h := mass_fit 4 (node3M tag a b c)
  simp only [mass, node3M, headCons, tailCons, addZ] at h
  have hbc : lit 2 ⊕ₚ (b ⊕ₚ c) ≤ₚ lit tag ⊕ₚ (a ⊕ₚ (b ⊕ₚ c)) :=
    leTrans (leAddRight (lit_two_le ht) (b ⊕ₚ c)) (leAddLeft (lit tag) (leParts' a (b ⊕ₚ c)))
  rw [← two_add_eq_SS]
  exact leTrans hbc h

private theorem node1_SS {tag : Nat} (ht : 2 ≤ tag) (a : M) :
    S (S a) ≤ₚ node1M tag a := by
  have h := mass_fit 2 (node1M tag a)
  simp only [mass, node1M, headCons, tailCons, addZ] at h
  rw [← two_add_eq_SS]
  exact leTrans (leAddRight (lit_two_le ht) a) h

private theorem fork_two_bound {tag : Nat} (ht : 2 ≤ tag) {a b t1 t2 : M}
    (ha : a ≠ Z) (hb : b ≠ Z) (ht1 : t1 ≤ₚ a ⊕ₚ a) (ht2 : t2 ≤ₚ b ⊕ₚ b) :
    O ⊕ₚ t1 ⊕ₚ t2 ⊕ₚ O ≤ₚ node2M tag a b ⊕ₚ node2M tag a b := by
  have hf := fork_budget (node2_SS ht a b)
  rw [job_pos a ha, job_pos b hb, job_pos _ (node2M_ne_zero tag a b), twice, twice, twice] at hf
  have hsum : O ⊕ₚ t1 ⊕ₚ t2 ⊕ₚ O = S (t1 ⊕ₚ t2 ⊕ₚ O) := by
    rw [O, addSucc, addZero, addAssoc, addAssoc, addSucc]
  rw [hsum]
  have hm : t1 ⊕ₚ t2 ⊕ₚ O ≤ₚ (a ⊕ₚ a) ⊕ₚ (b ⊕ₚ b) ⊕ₚ O :=
    leAddRight (leTrans (leAddRight ht1 t2) (leAddLeft (a ⊕ₚ a) ht2)) O
  exact leTrans (leSucc hm) hf

private theorem fork_three_bound {tag : Nat} (ht : 2 ≤ tag) (a : M) {b c t1 t2 : M}
    (hb : b ≠ Z) (hc : c ≠ Z) (ht1 : t1 ≤ₚ b ⊕ₚ b) (ht2 : t2 ≤ₚ c ⊕ₚ c) :
    O ⊕ₚ t1 ⊕ₚ t2 ⊕ₚ O ≤ₚ node3M tag a b c ⊕ₚ node3M tag a b c := by
  have hf := fork_budget (node3_SS ht a b c)
  rw [job_pos b hb, job_pos c hc, job_pos _ (node3M_ne_zero tag a b c), twice, twice, twice] at hf
  have hsum : O ⊕ₚ t1 ⊕ₚ t2 ⊕ₚ O = S (t1 ⊕ₚ t2 ⊕ₚ O) := by
    rw [O, addSucc, addZero, addAssoc, addAssoc, addSucc]
  rw [hsum]
  have hm : t1 ⊕ₚ t2 ⊕ₚ O ≤ₚ (b ⊕ₚ b) ⊕ₚ (c ⊕ₚ c) ⊕ₚ O :=
    leAddRight (leTrans (leAddRight ht1 t2) (leAddLeft (b ⊕ₚ b) ht2)) O
  exact leTrans (leSucc hm) hf

private theorem unary_one_bound {tag : Nat} (ht : 2 ≤ tag) {a t1 : M}
    (ha : a ≠ Z) (ht1 : t1 ≤ₚ a ⊕ₚ a) :
    O ⊕ₚ t1 ⊕ₚ O ≤ₚ node1M tag a ⊕ₚ node1M tag a := by
  have hu := unary_budget (node1_SS ht a)
  rw [job_pos a ha, job_pos _ (node1M_ne_zero tag a), twice, twice] at hu
  have hsum : O ⊕ₚ t1 ⊕ₚ O = S (t1 ⊕ₚ O) := by rw [O, addSucc, addZero, addSucc]
  rw [hsum]
  exact leTrans (leSucc (leAddRight ht1 O)) hu

private theorem unary_two_second_bound {tag : Nat} (ht : 2 ≤ tag) (a : M) {b t1 : M}
    (hb : b ≠ Z) (ht1 : t1 ≤ₚ b ⊕ₚ b) :
    O ⊕ₚ t1 ⊕ₚ O ≤ₚ node2M tag a b ⊕ₚ node2M tag a b := by
  have hss : S (S b) ≤ₚ node2M tag a b :=
    leTrans (leSucc (leSucc (leParts' a b))) (node2_SS ht a b)
  have hu := unary_budget hss
  rw [job_pos b hb, job_pos _ (node2M_ne_zero tag a b), twice, twice] at hu
  have hsum : O ⊕ₚ t1 ⊕ₚ O = S (t1 ⊕ₚ O) := by rw [O, addSucc, addZero, addSucc]
  rw [hsum]
  exact leTrans (leSucc (leAddRight ht1 O)) hu

private theorem tick_one_go (x g : M) :
    run tick O (StockFillFrozen.start x g) = goM x g Z Z := by
  rw [O, runS, runZ, StockFillFrozen.start, work_eq_node2, tick_cons, actM,
    ite_eq_left (fieldM_node2_0 0 x g), fieldM_node2_1, fieldM_node2_2]

theorem fillPR_slot (i g : M) : at2 fillPR (node1M 0 i) g = valAtM i g := by
  have hstep : run tick O (StockFillFrozen.start (node1M 0 i) g) = pairN Z (consN (valAtM i g) Z) := by
    rw [tick_one_go, goM, ite_eq_left (fieldM_node1_0 0 i), fieldM_node1_1]
  have hle : O ≤ₚ node1M 0 i ⊕ₚ node1M 0 i :=
    leTrans (leStep O) (two_le_of_pos (node1M_ne_zero 0 i))
  rw [exact_at _ _ _ _ hstep hle, headCons]

theorem fillPR_unit (g : M) : at2 fillPR (node0M 1) g = Z := by
  have hstep : run tick O (StockFillFrozen.start (node0M 1) g) = pairN Z (consN Z Z) := by
    rw [tick_one_go, goM, ite_eq_right (by rw [fieldM_node0_0]; exact lit_ne (by decide)),
      ite_eq_left (fieldM_node0_0 1)]
  have hle : O ≤ₚ node0M 1 ⊕ₚ node0M 1 :=
    leTrans (leStep O) (two_le_of_pos (node0M_ne_zero (M := M) 1))
  rw [exact_at _ _ _ _ hstep hle, headCons]

theorem fillPR_pair {a b : M} (ha : a ≠ Z) (hb : b ≠ Z) (g : M) :
    at2 fillPR (node2M 2 a b) g = node2M 1 (at2 fillPR a g) (at2 fillPR b g) := by
  obtain ⟨t1, ht1, hr1⟩ := tick_sub ha g (consN (work b g) (consN (node0M 1) Z)) Z
  obtain ⟨t2, ht2, hr2⟩ := tick_sub hb g (consN (node0M 1) Z) (consN (at2 fillPR a g) Z)
  have h0 : run tick O (StockFillFrozen.start (node2M 2 a b) g) =
      pairN (consN (work a g) (consN (work b g) (consN (node0M 1) Z))) Z := by
    rw [tick_one_go, goM, ite_eq_right (by rw [fieldM_node2_0]; exact lit_ne (by decide)),
      ite_eq_right (by rw [fieldM_node2_0]; exact lit_ne (by decide)),
      ite_eq_left (fieldM_node2_0 2 a b), fieldM_node2_1, fieldM_node2_2]
  have hfin : run tick (O ⊕ₚ t1 ⊕ₚ t2 ⊕ₚ O) (StockFillFrozen.start (node2M 2 a b) g) =
      pairN Z (consN (node2M 1 (at2 fillPR a g) (at2 fillPR b g)) Z) := by
    rw [runPlus, runPlus, runPlus, h0, hr1, hr2, O, runS, runZ, tick_cons, actM,
      ite_eq_right (by rw [fieldM_node0_0]; exact lit_ne (by decide)),
      ite_eq_left (fieldM_node0_0 1),
      fieldM_cons_zero, fieldM_cons_succ, fieldM_cons_zero, tailPR_cons, tailPR_cons]
  rw [exact_at _ _ _ _ hfin (fork_two_bound (by decide) ha hb ht1 ht2), headCons]

theorem fillPR_fn (p g : M) : at2 fillPR (node1M 3 p) g = node2M 2 p g := by
  have hstep : run tick O (StockFillFrozen.start (node1M 3 p) g) = pairN Z (consN (node2M 2 p g) Z) := by
    rw [tick_one_go, goM,
      ite_eq_right (by rw [fieldM_node1_0]; exact lit_ne (by decide)),
      ite_eq_right (by rw [fieldM_node1_0]; exact lit_ne (by decide)),
      ite_eq_right (by rw [fieldM_node1_0]; exact lit_ne (by decide)),
      ite_eq_left (fieldM_node1_0 3 p), fieldM_node1_1]
  have hle : O ≤ₚ node1M 3 p ⊕ₚ node1M 3 p :=
    leTrans (leStep O) (two_le_of_pos (node1M_ne_zero 3 p))
  rw [exact_at _ _ _ _ hstep hle, headCons]

theorem fillPR_one (p : M) {x : M} (hx : x ≠ Z) (g : M) :
    at2 fillPR (node2M 4 p x) g = node2M 2 p (consN (at2 fillPR x g) Z) := by
  obtain ⟨t1, ht1, hr1⟩ := tick_sub hx g (consN (node1M 2 p) Z) Z
  have h0 : run tick O (StockFillFrozen.start (node2M 4 p x) g) =
      pairN (consN (work x g) (consN (node1M 2 p) Z)) Z := by
    rw [tick_one_go, goM,
      ite_eq_right (by rw [fieldM_node2_0]; exact lit_ne (by decide)),
      ite_eq_right (by rw [fieldM_node2_0]; exact lit_ne (by decide)),
      ite_eq_right (by rw [fieldM_node2_0]; exact lit_ne (by decide)),
      ite_eq_right (by rw [fieldM_node2_0]; exact lit_ne (by decide)),
      ite_eq_left (fieldM_node2_0 4 p x), fieldM_node2_1, fieldM_node2_2]
  have hfin : run tick (O ⊕ₚ t1 ⊕ₚ O) (StockFillFrozen.start (node2M 4 p x) g) =
      pairN Z (consN (node2M 2 p (consN (at2 fillPR x g) Z)) Z) := by
    rw [runPlus, runPlus, h0, hr1, O, runS, runZ, tick_cons, actM,
      ite_eq_right (by rw [fieldM_node1_0]; exact lit_ne (by decide)),
      ite_eq_right (by rw [fieldM_node1_0]; exact lit_ne (by decide)),
      ite_eq_left (fieldM_node1_0 2 p), fieldM_node1_1, fieldM_cons_zero, tailPR_cons]
  rw [exact_at _ _ _ _ hfin (unary_two_second_bound (by decide) p hx ht1), headCons]

theorem fillPR_two (p : M) {x y : M} (hx : x ≠ Z) (hy : y ≠ Z) (g : M) :
    at2 fillPR (node3M 5 p x y) g = node2M 2 p (consN (at2 fillPR x g) (consN (at2 fillPR y g) Z)) := by
  obtain ⟨t1, ht1, hr1⟩ := tick_sub hx g (consN (work y g) (consN (node1M 3 p) Z)) Z
  obtain ⟨t2, ht2, hr2⟩ := tick_sub hy g (consN (node1M 3 p) Z) (consN (at2 fillPR x g) Z)
  have h0 : run tick O (StockFillFrozen.start (node3M 5 p x y) g) =
      pairN (consN (work x g) (consN (work y g) (consN (node1M 3 p) Z))) Z := by
    rw [tick_one_go, goM,
      ite_eq_right (by rw [fieldM_node3_0]; exact lit_ne (by decide)),
      ite_eq_right (by rw [fieldM_node3_0]; exact lit_ne (by decide)),
      ite_eq_right (by rw [fieldM_node3_0]; exact lit_ne (by decide)),
      ite_eq_right (by rw [fieldM_node3_0]; exact lit_ne (by decide)),
      ite_eq_right (by rw [fieldM_node3_0]; exact lit_ne (by decide)),
      ite_eq_left (fieldM_node3_0 5 p x y), fieldM_node3_1, fieldM_node3_2, fieldM_node3_3]
  have hfin : run tick (O ⊕ₚ t1 ⊕ₚ t2 ⊕ₚ O) (StockFillFrozen.start (node3M 5 p x y) g) =
      pairN Z (consN (node2M 2 p (consN (at2 fillPR x g) (consN (at2 fillPR y g) Z))) Z) := by
    rw [runPlus, runPlus, runPlus, h0, hr1, hr2, O, runS, runZ, tick_cons, actM,
      ite_eq_right (by rw [fieldM_node1_0]; exact lit_ne (by decide)),
      ite_eq_right (by rw [fieldM_node1_0]; exact lit_ne (by decide)),
      ite_eq_right (by rw [fieldM_node1_0]; exact lit_ne (by decide)),
      ite_eq_left (fieldM_node1_0 3 p), fieldM_node1_1,
      fieldM_cons_zero, fieldM_cons_succ, fieldM_cons_zero, tailPR_cons, tailPR_cons]
  rw [exact_at _ _ _ _ hfin (fork_three_bound (by decide) p hx hy ht1 ht2), headCons]

theorem fillPR_stop (g : M) : at2 fillPR (node0M 6) g = Z := by
  have hstep : run tick O (StockFillFrozen.start (node0M 6) g) = pairN Z (consN Z Z) := by
    rw [tick_one_go, goM,
      ite_eq_right (by rw [fieldM_node0_0]; exact lit_ne (by decide)),
      ite_eq_right (by rw [fieldM_node0_0]; exact lit_ne (by decide)),
      ite_eq_right (by rw [fieldM_node0_0]; exact lit_ne (by decide)),
      ite_eq_right (by rw [fieldM_node0_0]; exact lit_ne (by decide)),
      ite_eq_right (by rw [fieldM_node0_0]; exact lit_ne (by decide)),
      ite_eq_right (by rw [fieldM_node0_0]; exact lit_ne (by decide)),
      ite_eq_left (fieldM_node0_0 6)]
  have hle : O ≤ₚ node0M 6 ⊕ₚ node0M 6 :=
    leTrans (leStep O) (two_le_of_pos (node0M_ne_zero (M := M) 6))
  rw [exact_at _ _ _ _ hstep hle, headCons]

theorem fillPR_reserve {p : M} (hp : p ≠ Z) (g : M) :
    at2 fillPR (node1M 7 p) g = node1M 1 (at2 fillPR p g) := by
  obtain ⟨t1, ht1, hr1⟩ := tick_sub hp g (consN (node0M 4) Z) Z
  have h0 : run tick O (StockFillFrozen.start (node1M 7 p) g) =
      pairN (consN (work p g) (consN (node0M 4) Z)) Z := by
    rw [tick_one_go, goM,
      ite_eq_right (by rw [fieldM_node1_0]; exact lit_ne (by decide)),
      ite_eq_right (by rw [fieldM_node1_0]; exact lit_ne (by decide)),
      ite_eq_right (by rw [fieldM_node1_0]; exact lit_ne (by decide)),
      ite_eq_right (by rw [fieldM_node1_0]; exact lit_ne (by decide)),
      ite_eq_right (by rw [fieldM_node1_0]; exact lit_ne (by decide)),
      ite_eq_right (by rw [fieldM_node1_0]; exact lit_ne (by decide)),
      ite_eq_right (by rw [fieldM_node1_0]; exact lit_ne (by decide)),
      ite_eq_left (fieldM_node1_0 7 p), fieldM_node1_1]
  have hfin : run tick (O ⊕ₚ t1 ⊕ₚ O) (StockFillFrozen.start (node1M 7 p) g) =
      pairN Z (consN (node1M 1 (at2 fillPR p g)) Z) := by
    rw [runPlus, runPlus, h0, hr1, O, runS, runZ, tick_cons, actM,
      ite_eq_right (by rw [fieldM_node0_0]; exact lit_ne (by decide)),
      ite_eq_right (by rw [fieldM_node0_0]; exact lit_ne (by decide)),
      ite_eq_right (by rw [fieldM_node0_0]; exact lit_ne (by decide)),
      ite_eq_right (by rw [fieldM_node0_0]; exact lit_ne (by decide)),
      ite_eq_left (fieldM_node0_0 4), fieldM_cons_zero, tailPR_cons]
  rw [exact_at _ _ _ _ hfin (unary_one_bound (by decide) hp ht1), headCons]

theorem fillPR_both (flag : M) {p q : M} (hp : p ≠ Z) (hq : q ≠ Z) (g : M) :
    at2 fillPR (node3M 8 flag p q) g = node3M 2 flag (at2 fillPR p g) (at2 fillPR q g) := by
  obtain ⟨t1, ht1, hr1⟩ := tick_sub hp g (consN (work q g) (consN (node1M 5 flag) Z)) Z
  obtain ⟨t2, ht2, hr2⟩ := tick_sub hq g (consN (node1M 5 flag) Z) (consN (at2 fillPR p g) Z)
  have h0 : run tick O (StockFillFrozen.start (node3M 8 flag p q) g) =
      pairN (consN (work p g) (consN (work q g) (consN (node1M 5 flag) Z))) Z := by
    rw [tick_one_go, goM,
      ite_eq_right (by rw [fieldM_node3_0]; exact lit_ne (by decide)),
      ite_eq_right (by rw [fieldM_node3_0]; exact lit_ne (by decide)),
      ite_eq_right (by rw [fieldM_node3_0]; exact lit_ne (by decide)),
      ite_eq_right (by rw [fieldM_node3_0]; exact lit_ne (by decide)),
      ite_eq_right (by rw [fieldM_node3_0]; exact lit_ne (by decide)),
      ite_eq_right (by rw [fieldM_node3_0]; exact lit_ne (by decide)),
      ite_eq_right (by rw [fieldM_node3_0]; exact lit_ne (by decide)),
      ite_eq_right (by rw [fieldM_node3_0]; exact lit_ne (by decide)),
      ite_eq_left (fieldM_node3_0 8 flag p q), fieldM_node3_1, fieldM_node3_2, fieldM_node3_3]
  have hfin : run tick (O ⊕ₚ t1 ⊕ₚ t2 ⊕ₚ O) (StockFillFrozen.start (node3M 8 flag p q) g) =
      pairN Z (consN (node3M 2 flag (at2 fillPR p g) (at2 fillPR q g)) Z) := by
    rw [runPlus, runPlus, runPlus, h0, hr1, hr2, O, runS, runZ, tick_cons, actM,
      ite_eq_right (by rw [fieldM_node1_0]; exact lit_ne (by decide)),
      ite_eq_right (by rw [fieldM_node1_0]; exact lit_ne (by decide)),
      ite_eq_right (by rw [fieldM_node1_0]; exact lit_ne (by decide)),
      ite_eq_right (by rw [fieldM_node1_0]; exact lit_ne (by decide)),
      ite_eq_right (by rw [fieldM_node1_0]; exact lit_ne (by decide)),
      ite_eq_left (fieldM_node1_0 5 flag), fieldM_node1_1,
      fieldM_cons_zero, fieldM_cons_succ, fieldM_cons_zero, tailPR_cons, tailPR_cons]
  rw [exact_at _ _ _ _ hfin (fork_three_bound (by decide) flag hp hq ht1 ht2), headCons]

theorem fillPR_use {f x : M} (hf : f ≠ Z) (hx : x ≠ Z) (g : M) :
    at2 fillPR (node2M 9 f x) g = node2M 3 (at2 fillPR f g) (at2 fillPR x g) := by
  obtain ⟨t1, ht1, hr1⟩ := tick_sub hf g (consN (work x g) (consN (node0M 6) Z)) Z
  obtain ⟨t2, ht2, hr2⟩ := tick_sub hx g (consN (node0M 6) Z) (consN (at2 fillPR f g) Z)
  have h0 : run tick O (StockFillFrozen.start (node2M 9 f x) g) =
      pairN (consN (work f g) (consN (work x g) (consN (node0M 6) Z))) Z := by
    rw [tick_one_go, goM,
      ite_eq_right (by rw [fieldM_node2_0]; exact lit_ne (by decide)),
      ite_eq_right (by rw [fieldM_node2_0]; exact lit_ne (by decide)),
      ite_eq_right (by rw [fieldM_node2_0]; exact lit_ne (by decide)),
      ite_eq_right (by rw [fieldM_node2_0]; exact lit_ne (by decide)),
      ite_eq_right (by rw [fieldM_node2_0]; exact lit_ne (by decide)),
      ite_eq_right (by rw [fieldM_node2_0]; exact lit_ne (by decide)),
      ite_eq_right (by rw [fieldM_node2_0]; exact lit_ne (by decide)),
      ite_eq_right (by rw [fieldM_node2_0]; exact lit_ne (by decide)),
      ite_eq_right (by rw [fieldM_node2_0]; exact lit_ne (by decide)),
      ite_eq_left (fieldM_node2_0 9 f x), fieldM_node2_1, fieldM_node2_2]
  have hfin : run tick (O ⊕ₚ t1 ⊕ₚ t2 ⊕ₚ O) (StockFillFrozen.start (node2M 9 f x) g) =
      pairN Z (consN (node2M 3 (at2 fillPR f g) (at2 fillPR x g)) Z) := by
    rw [runPlus, runPlus, runPlus, h0, hr1, hr2, O, runS, runZ, tick_cons, actM,
      ite_eq_right (by rw [fieldM_node0_0]; exact lit_ne (by decide)),
      ite_eq_right (by rw [fieldM_node0_0]; exact lit_ne (by decide)),
      ite_eq_right (by rw [fieldM_node0_0]; exact lit_ne (by decide)),
      ite_eq_right (by rw [fieldM_node0_0]; exact lit_ne (by decide)),
      ite_eq_right (by rw [fieldM_node0_0]; exact lit_ne (by decide)),
      ite_eq_right (by rw [fieldM_node0_0]; exact lit_ne (by decide)),
      ite_eq_left (fieldM_node0_0 6),
      fieldM_cons_zero, fieldM_cons_succ, fieldM_cons_zero, tailPR_cons, tailPR_cons]
  rw [exact_at _ _ _ _ hfin (fork_two_bound (by decide) hf hx ht1 ht2), headCons]

theorem fillPR_push {x p : M} (hx : x ≠ Z) (hp : p ≠ Z) (g : M) :
    at2 fillPR (node2M 10 x p) g = at2 fillPR p (consN (at2 fillPR x g) g) := by
  obtain ⟨t1, ht1, hr1⟩ := tick_sub hx g (consN (node2M 7 p g) Z) Z
  obtain ⟨t2, ht2, hr2⟩ := tick_sub hp (consN (at2 fillPR x g) g) Z Z
  have h0 : run tick O (StockFillFrozen.start (node2M 10 x p) g) =
      pairN (consN (work x g) (consN (node2M 7 p g) Z)) Z := by
    rw [tick_one_go, goM,
      ite_eq_right (by rw [fieldM_node2_0]; exact lit_ne (by decide)),
      ite_eq_right (by rw [fieldM_node2_0]; exact lit_ne (by decide)),
      ite_eq_right (by rw [fieldM_node2_0]; exact lit_ne (by decide)),
      ite_eq_right (by rw [fieldM_node2_0]; exact lit_ne (by decide)),
      ite_eq_right (by rw [fieldM_node2_0]; exact lit_ne (by decide)),
      ite_eq_right (by rw [fieldM_node2_0]; exact lit_ne (by decide)),
      ite_eq_right (by rw [fieldM_node2_0]; exact lit_ne (by decide)),
      ite_eq_right (by rw [fieldM_node2_0]; exact lit_ne (by decide)),
      ite_eq_right (by rw [fieldM_node2_0]; exact lit_ne (by decide)),
      ite_eq_right (by rw [fieldM_node2_0]; exact lit_ne (by decide)),
      ite_eq_left (fieldM_node2_0 10 x p), fieldM_node2_1, fieldM_node2_2]
  have hop7 : at1 tick (pairN (consN (node2M 7 p g) Z) (consN (at2 fillPR x g) Z)) =
      pairN (consN (work p (consN (at2 fillPR x g) g)) Z) Z := by
    rw [tick_cons, actM,
      ite_eq_right (by rw [fieldM_node2_0]; exact lit_ne (by decide)),
      ite_eq_right (by rw [fieldM_node2_0]; exact lit_ne (by decide)),
      ite_eq_right (by rw [fieldM_node2_0]; exact lit_ne (by decide)),
      ite_eq_right (by rw [fieldM_node2_0]; exact lit_ne (by decide)),
      ite_eq_right (by rw [fieldM_node2_0]; exact lit_ne (by decide)),
      ite_eq_right (by rw [fieldM_node2_0]; exact lit_ne (by decide)),
      ite_eq_right (by rw [fieldM_node2_0]; exact lit_ne (by decide)),
      fieldM_node2_1, fieldM_node2_2, fieldM_cons_zero, tailPR_cons]
  have hfin : run tick (O ⊕ₚ t1 ⊕ₚ O ⊕ₚ t2) (StockFillFrozen.start (node2M 10 x p) g) =
      pairN Z (consN (at2 fillPR p (consN (at2 fillPR x g) g)) Z) := by
    rw [runPlus, runPlus, runPlus, h0, hr1, O, runS, runZ, hop7, hr2]
  have hle : O ⊕ₚ t1 ⊕ₚ O ⊕ₚ t2 ≤ₚ node2M 10 x p ⊕ₚ node2M 10 x p := by
    have hcomm : O ⊕ₚ t1 ⊕ₚ O ⊕ₚ t2 = O ⊕ₚ t1 ⊕ₚ t2 ⊕ₚ O := by
      simp only [addAssoc]
      congr 1; congr 1; exact addComm O t2
    rw [hcomm]
    exact fork_two_bound (by decide) hx hp ht1 ht2
  rw [exact_at _ _ _ _ hfin hle, headCons]

theorem fillPR_route (is : M) {p : M} (hp : p ≠ Z) (g : M) :
    at2 fillPR (node2M 11 is p) g = at2 fillPR p (selectRowsM is g) := by
  obtain ⟨t1, ht1, hr1⟩ := tick_sub hp (selectRowsM is g) Z Z
  have h0 : run tick O (StockFillFrozen.start (node2M 11 is p) g) =
      pairN (consN (work p (selectRowsM is g)) Z) Z := by
    rw [tick_one_go, goM,
      ite_eq_right (by rw [fieldM_node2_0]; exact lit_ne (by decide)),
      ite_eq_right (by rw [fieldM_node2_0]; exact lit_ne (by decide)),
      ite_eq_right (by rw [fieldM_node2_0]; exact lit_ne (by decide)),
      ite_eq_right (by rw [fieldM_node2_0]; exact lit_ne (by decide)),
      ite_eq_right (by rw [fieldM_node2_0]; exact lit_ne (by decide)),
      ite_eq_right (by rw [fieldM_node2_0]; exact lit_ne (by decide)),
      ite_eq_right (by rw [fieldM_node2_0]; exact lit_ne (by decide)),
      ite_eq_right (by rw [fieldM_node2_0]; exact lit_ne (by decide)),
      ite_eq_right (by rw [fieldM_node2_0]; exact lit_ne (by decide)),
      ite_eq_right (by rw [fieldM_node2_0]; exact lit_ne (by decide)),
      ite_eq_right (by rw [fieldM_node2_0]; exact lit_ne (by decide)),
      ite_eq_left (fieldM_node2_0 11 is p), fieldM_node2_1, fieldM_node2_2]
  have hfin : run tick (O ⊕ₚ t1) (StockFillFrozen.start (node2M 11 is p) g) =
      pairN Z (consN (at2 fillPR p (selectRowsM is g)) Z) := by
    rw [runPlus, h0, hr1]
  have hle : O ⊕ₚ t1 ≤ₚ node2M 11 is p ⊕ₚ node2M 11 is p :=
    leTrans (leParts (O ⊕ₚ t1) O) (unary_two_second_bound (by decide) is hp ht1)
  rw [exact_at _ _ _ _ hfin hle, headCons]

theorem fillPR_split_pair {p : M} (hp : p ≠ Z) (u v g : M) :
    at2 fillPR (node1M 12 p) (consN (node2M 1 u v) g) = at2 fillPR p (consN u (consN v g)) := by
  obtain ⟨t1, ht1, hr1⟩ := tick_sub hp (consN u (consN v g)) Z Z
  have h0 : run tick O (StockFillFrozen.start (node1M 12 p) (consN (node2M 1 u v) g)) =
      pairN (consN (work p (consN u (consN v g))) Z) Z := by
    rw [tick_one_go, goM,
      ite_eq_right (by rw [fieldM_node1_0]; exact lit_ne (by decide)),
      ite_eq_right (by rw [fieldM_node1_0]; exact lit_ne (by decide)),
      ite_eq_right (by rw [fieldM_node1_0]; exact lit_ne (by decide)),
      ite_eq_right (by rw [fieldM_node1_0]; exact lit_ne (by decide)),
      ite_eq_right (by rw [fieldM_node1_0]; exact lit_ne (by decide)),
      ite_eq_right (by rw [fieldM_node1_0]; exact lit_ne (by decide)),
      ite_eq_right (by rw [fieldM_node1_0]; exact lit_ne (by decide)),
      ite_eq_right (by rw [fieldM_node1_0]; exact lit_ne (by decide)),
      ite_eq_right (by rw [fieldM_node1_0]; exact lit_ne (by decide)),
      ite_eq_right (by rw [fieldM_node1_0]; exact lit_ne (by decide)),
      ite_eq_right (by rw [fieldM_node1_0]; exact lit_ne (by decide)),
      ite_eq_right (by rw [fieldM_node1_0]; exact lit_ne (by decide)),
      fieldM_cons_zero, ite_eq_left (fieldM_node2_0 1 u v),
      fieldM_node1_1, fieldM_node2_1, fieldM_node2_2, tailPR_cons]
  have hfin : run tick (O ⊕ₚ t1) (StockFillFrozen.start (node1M 12 p) (consN (node2M 1 u v) g)) =
      pairN Z (consN (at2 fillPR p (consN u (consN v g))) Z) := by
    rw [runPlus, h0, hr1]
  have hle : O ⊕ₚ t1 ≤ₚ node1M 12 p ⊕ₚ node1M 12 p :=
    leTrans (leParts (O ⊕ₚ t1) O) (unary_one_bound (by decide) hp ht1)
  rw [exact_at _ _ _ _ hfin hle, headCons]

theorem fillPR_split_miss (p g : M) (hm : fieldM (fieldM g 0) 0 ≠ lit 1) :
    at2 fillPR (node1M 12 p) g = Z := by
  have h0 : run tick O (StockFillFrozen.start (node1M 12 p) g) = pairN Z (consN Z Z) := by
    rw [tick_one_go, goM,
      ite_eq_right (by rw [fieldM_node1_0]; exact lit_ne (by decide)),
      ite_eq_right (by rw [fieldM_node1_0]; exact lit_ne (by decide)),
      ite_eq_right (by rw [fieldM_node1_0]; exact lit_ne (by decide)),
      ite_eq_right (by rw [fieldM_node1_0]; exact lit_ne (by decide)),
      ite_eq_right (by rw [fieldM_node1_0]; exact lit_ne (by decide)),
      ite_eq_right (by rw [fieldM_node1_0]; exact lit_ne (by decide)),
      ite_eq_right (by rw [fieldM_node1_0]; exact lit_ne (by decide)),
      ite_eq_right (by rw [fieldM_node1_0]; exact lit_ne (by decide)),
      ite_eq_right (by rw [fieldM_node1_0]; exact lit_ne (by decide)),
      ite_eq_right (by rw [fieldM_node1_0]; exact lit_ne (by decide)),
      ite_eq_right (by rw [fieldM_node1_0]; exact lit_ne (by decide)),
      ite_eq_right (by rw [fieldM_node1_0]; exact lit_ne (by decide)),
      ite_eq_right hm]
  have hle : O ≤ₚ node1M 12 p ⊕ₚ node1M 12 p :=
    leTrans (leStep O) (two_le_of_pos (node1M_ne_zero 12 p))
  rw [exact_at _ _ _ _ h0 hle, headCons]

#print axioms priorM_tableM
#print axioms lenPR_cons
#print axioms selectRowsM_cons
#print axioms nextPR_cap
#print axioms nextPR_both
#print axioms nextPR_apply_fn
#print axioms tick_sub
#print axioms fillPR_slot
#print axioms fillPR_unit
#print axioms fillPR_pair
#print axioms fillPR_fn
#print axioms fillPR_one
#print axioms fillPR_two
#print axioms fillPR_stop
#print axioms fillPR_reserve
#print axioms fillPR_both
#print axioms fillPR_use
#print axioms fillPR_push
#print axioms fillPR_route
#print axioms fillPR_split_pair
#print axioms fillPR_split_miss

end StockSponsor.PRA
