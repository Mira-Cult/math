import StockSponsorPRAFill

/-!
**Search terms** · arbitrary PRA model | strong induction | structural list induction |
foldrPR | Bill combinators | all 10 exec instruction fillPR equations |
all 12 play and arithmetic withdrawM debit equations

Proves in every PRA model `[Ops M] [Model M]`:
1. Strong (course-of-values) induction and structural packed-list induction
   for any PR-decidable predicate/equation (`strong_induction`, `list_induction_eq`).
2. Exact right fold `foldrPR` (`foldrM_Z`, `foldrM_cons`, `foldrM_app`) and
   associativity/identity of `StockRawAppend.app`.
3. Exact `fillPR` substitution equations for all fixed Bill combinators
   (`send`, `take`, `give`, `denyOut`, `affirmOut`, `selectBody`, `passLine`,
   `useLine`, `inspectPair`), `lineArgs` / `pendingLines`, and all 10 `exec`
   instructions (`thin`, `cut`, `splitAt`, `offer`, `family`, `extend`,
   `aliasAt`, `haltAt`, `link`, `chargeLine`).
4. Exact 1-, 2-, and 3-step `withdrawM` debit equations for all `exec`, `play`,
   `arith`, and `retLine` cases (arbitrary-PRA-model counterpart of
   `StockSponsorPlay.play_heads`, `StockSponsorDebit.instruction_exact`,
   `StockSponsorDebit.arithmetic`, and `StockSponsorDebit.returnLine`).
-/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.PRA
open Aperture.Bridge (PR)
open Aperture.Code (one two inc pred chooseZero add sub eqIf ltIf pair first second hd tl iterate)
open Aperture.PRA
open Aperture.PRA.StockPairRaw (cons_eta head_zero tail_zero)
open Aperture.PRA.StockWordFields (push_model tail_model head_model)
open Aperture.PRA.StockRawAppend (value_model tail_remove app appPR app_exact app_zero app_cons)
open StockIndexedUnifiedPRScaffold (tailPR valuePR)
open StockIndexedUnifiedPRPaint (pushPR)
open StockSponsor.Number (fillPR nextPR nextOptPR withdrawPR)

variable {M : Type} [Ops M] [Model M]

/-! ### Strong (course-of-values) and structural list induction in arbitrary PRA models -/

def firstBadPR (q : PR 2) : PR 2 :=
  .recN .zero (chooseZero (.proj 0)
    (chooseZero (two q (.proj 1) (.proj 2)) .zero (inc (.proj 1))) (.proj 0))

theorem firstBad_Z (q : PR 2) (env : M) : at2 (firstBadPR q) Z env = Z := by
  unfold at2 firstBadPR
  rw [Equations.recZ, Equations.zero]

theorem firstBad_S (q : PR 2) (n env : M) :
    at2 (firstBadPR q) (S n) env =
      Aperture.PRA.cond (at2 (firstBadPR q) n env)
        (Aperture.PRA.cond (at2 q n env) Z (S n))
        (at2 (firstBadPR q) n env) := by
  unfold at2 firstBadPR
  rw [Equations.recS, chooseE, chooseE, twoE, incE, Equations.zero,
    Equations.proj, Equations.proj, Equations.proj]
  rfl

private theorem le_antisym_local {a b : M} (hab : a ≤ₚ b) (hba : b ≤ₚ a) : a = b := by
  by_cases h2 : b ⊖ₚ a = Z
  · have h1 := invSub a b hab
    rw [h2, addZ] at h1
    exact h1
  · exfalso
    have h1 := invSub a b hab
    have hlt : S a ≤ₚ b := by
      rw [← h1, ← pos h2, addS]
      exact leSucc (leParts a _)
    exact notLT a (leTrans hlt hba)

private theorem firstBad_sound (q : PR 2) (env j : M) :
    ∀ n : M, j <ₚ n → at2 (firstBadPR q) n env = Z → at2 q j env = Z := by
  refine Model.induction (fun n => j <ₚ n → at2 (firstBadPR q) n env = Z → at2 q j env = Z)
    (by unfold LTh LEq; pra_matrix) ?_ ?_
  · intro hlt _; exact False.elim (noSuccZ j hlt)
  · intro n ih hlt hfb
    rw [firstBad_S] at hfb
    have hprev : at2 (firstBadPR q) n env = Z := by
      by_cases h : at2 (firstBadPR q) n env = Z
      · exact h
      · rw [condNZ h] at hfb; exact False.elim (h hfb)
    rw [hprev, condZ] at hfb
    have hqn : at2 q n env = Z := by
      by_cases h : at2 q n env = Z
      · exact h
      · rw [condNZ h] at hfb; exact False.elim (Equations.nz n hfb)
    have hle : j ≤ₚ n := lePred hlt
    by_cases heq : j = n
    · rw [heq]; exact hqn
    · have hlt' : j <ₚ n := by
        rcases leOrLt (S j) n with hs | hge
        · exact hs
        · have hnj : n ≤ₚ j := lePred hge
          exact False.elim (heq (le_antisym_local hle hnj))
      exact ih hlt' hprev

/-- Strong (course-of-values) induction for any PR predicate `at2 q x env = Z`
in every PRA model `M`. -/
theorem strong_induction (q : PR 2) (env : M)
    (step : ∀ x : M, (∀ y : M, y <ₚ x → at2 q y env = Z) → at2 q x env = Z) :
    ∀ x : M, at2 q x env = Z := by
  have hall : ∀ n : M, at2 (firstBadPR q) n env = Z := by
    refine Model.induction (fun n => at2 (firstBadPR q) n env = Z) (by pra_matrix) ?_ ?_
    · exact firstBad_Z q env
    · intro n ih
      have hqn : at2 q n env = Z := step n (fun y hlt => firstBad_sound q env y n hlt ih)
      rw [firstBad_S, ih, condZ, hqn, condZ]
  intro x
  exact firstBad_sound q env x (S x) (leR (S x)) (hall (S x))

def eqZeroPR (f g : PR 2) : PR 2 := eqIf f g .zero (inc .zero)

theorem eqZero_iff (f g : PR 2) (x env : M) :
    at2 (eqZeroPR f g) x env = Z ↔ at2 f x env = at2 g x env := by
  unfold at2 eqZeroPR
  constructor
  · intro h
    by_cases e : at2 f x env = at2 g x env
    · exact e
    · rw [eqIfDiff _ _ _ _ _ e, incE, Equations.zero] at h
      exact False.elim (Equations.nz Z h)
  · intro e
    rw [eqIfSame _ _ _ _ _ e, Equations.zero]

theorem strong_induction_eq (f g : PR 2) (env : M)
    (step : ∀ x : M, (∀ y : M, y <ₚ x → at2 f y env = at2 g y env) → at2 f x env = at2 g x env) :
    ∀ x : M, at2 f x env = at2 g x env := by
  have h := strong_induction (eqZeroPR f g) env (fun x ih =>
    (eqZero_iff f g x env).mpr (step x (fun y hlt => (eqZero_iff f g y env).mp (ih y hlt))))
  intro x
  exact (eqZero_iff f g x env).mp (h x)

theorem list_induction_eq (f g : PR 2) (env : M)
    (base : at2 f Z env = at2 g Z env)
    (cons : ∀ a w : M, at2 f w env = at2 g w env → at2 f (consN a w) env = at2 g (consN a w) env) :
    ∀ x : M, at2 f x env = at2 g x env := by
  refine strong_induction_eq f g env ?_
  intro x ih
  by_cases hz : x = Z
  · rw [hz]; exact base
  · have hlt : tail x <ₚ x := by
      have hs : S (tail x) ≤ₚ S (pairN (Aperture.PRA.head x) (tail x)) := leSucc (sndSmall _ _)
      change S (tail x) ≤ₚ consN (Aperture.PRA.head x) (tail x) at hs
      rwa [cons_eta x hz] at hs
    rw [← cons_eta x hz]
    exact cons (Aperture.PRA.head x) (tail x) (ih (tail x) hlt)

/-! ### `app` monoid laws and generic right fold `foldrPR` in arbitrary PRA models -/

theorem app_nil_right (xs : M) : app xs Z = xs := by
  have hp : ∀ x : M, at2 (.proj 0) x Z = x := fun x => by
    unfold at2; rw [Equations.proj]; rfl
  have h := list_induction_eq (M := M) appPR (.proj 0) Z
    (by rw [app_exact, hp, app_zero])
    (fun a w ih => by
      rw [app_exact, hp] at ih ⊢
      rw [app_cons, ih])
    xs
  rwa [app_exact, hp] at h

theorem app_assoc (xs ys zs : M) : app (app xs ys) zs = app xs (app ys zs) := by
  let f : PR 2 := two appPR (two appPR (.proj 0) (one Aperture.Code.first (.proj 1)))
    (one Aperture.Code.second (.proj 1))
  let g : PR 2 := two appPR (.proj 0)
    (two appPR (one Aperture.Code.first (.proj 1)) (one Aperture.Code.second (.proj 1)))
  have fe : ∀ x : M, at2 f x (pairN ys zs) = app (app x ys) zs := by
    intro x
    unfold at2 f
    rw [twoE, twoE, oneE, oneE, Equations.proj, Equations.proj, fE, gE]
    have hp0 : push x (push (pairN ys zs) Fin.elim0) 0 = x := rfl
    have hp1 : push x (push (pairN ys zs) Fin.elim0) 1 = pairN ys zs := rfl
    rw [hp0, hp1, fstPair, sndPair, app_exact, app_exact]
  have ge : ∀ x : M, at2 g x (pairN ys zs) = app x (app ys zs) := by
    intro x
    unfold at2 g
    rw [twoE, twoE, oneE, oneE, Equations.proj, Equations.proj, fE, gE]
    have hp0 : push x (push (pairN ys zs) Fin.elim0) 0 = x := rfl
    have hp1 : push x (push (pairN ys zs) Fin.elim0) 1 = pairN ys zs := rfl
    rw [hp0, hp1, fstPair, sndPair, app_exact, app_exact]
  have h := list_induction_eq f g (pairN ys zs)
    (by rw [fe, ge, app_zero, app_zero])
    (fun a w ih => by rw [fe, ge] at ih ⊢; rw [app_cons, app_cons, app_cons, ih])
    xs
  rwa [fe, ge] at h

def foldrEvolve (step : PR 2) : PR 1 :=
  let i := one Aperture.Code.first (.proj 0)
  let old := one Aperture.Code.second (.proj 0)
  let w := inc i
  let a := hd w
  let t := tl w
  let row := two step a (valuePR (sub i t) old)
  pair w (pushPR row old)

def foldrPR (step : PR 2) : PR 2 :=
  let i := PR.proj 0
  let z := PR.proj 1
  let st := pair .zero (pushPR z .zero)
  hd (one Aperture.Code.second (two (iterate (foldrEvolve step)) i st))

def foldrM (step : PR 2) (w z : M) : M := at2 (foldrPR step) w z

private def foldrFlow (step : PR 2) (z i : M) : M :=
  run (foldrEvolve step) i (pairN Z (consN z Z))

private def foldrTable (step : PR 2) (z i : M) : M :=
  G (foldrFlow step z i)

private theorem foldrEvolve_exact (step : PR 2) (s : M) :
    at1 (foldrEvolve step) s =
      pairN (S (F s))
        (consN (at2 step (Aperture.PRA.head (S (F s)))
          (valAtM (F s ⊖ₚ tail (S (F s))) (G s))) (G s)) := by
  unfold at1 foldrEvolve
  simp only [headE, tailE, oneE, twoE, value_model, incE, subE, pairE, push_model, Equations.proj]
  rfl

private theorem foldr_pos (step : PR 2) (z i : M) : F (foldrFlow step z i) = i := by
  refine Model.induction (fun j => F (foldrFlow step z j) = j)
    (by unfold foldrFlow run F; pra_matrix) ?_ ?_ i
  · rw [foldrFlow, runZ, fstPair]
  · intro j ih
    unfold foldrFlow at ih ⊢
    rw [runS, foldrEvolve_exact, fstPair, ih]

private theorem foldr_table_S (step : PR 2) (z i : M) :
    foldrTable step z (S i) =
      consN (at2 step (Aperture.PRA.head (S i))
        (valAtM (i ⊖ₚ tail (S i)) (foldrTable step z i))) (foldrTable step z i) := by
  unfold foldrTable
  rw [show foldrFlow step z (S i) = at1 (foldrEvolve step) (foldrFlow step z i) from runS _ _ _,
    foldrEvolve_exact, sndPair, foldr_pos]

private theorem foldr_earlier (step : PR 2) (z j d : M) :
    run tailPR d (foldrTable step z (j ⊕ₚ d)) = foldrTable step z j := by
  refine Model.induction (fun i => run tailPR i (foldrTable step z (j ⊕ₚ i)) = foldrTable step z j)
    (by unfold foldrTable foldrFlow G run; pra_matrix) ?_ ?_ d
  · rw [addZ, runZ]
  · intro i ih
    rw [addS, foldr_table_S, tail_remove, ih]

theorem foldrM_eq_head (step : PR 2) (w z : M) :
    foldrM step w z = Aperture.PRA.head (foldrTable step z w) := by
  let a := push w (push z Fin.elim0)
  have h0 : a 0 = w := rfl
  have h1 : a 1 = z := rfl
  change eval (foldrPR step) a = _
  unfold foldrPR foldrTable foldrFlow
  simp only [headE, oneE, twoE, pairE, push_model, Equations.proj, Equations.zero, h0, h1]
  rfl

theorem foldrM_Z (step : PR 2) (z : M) : foldrM step Z z = z := by
  rw [foldrM_eq_head, foldrTable, foldrFlow, runZ, sndPair, headCons]

theorem foldrM_cons (step : PR 2) (a w z : M) :
    foldrM step (consN a w) z = at2 step a (foldrM step w z) := by
  rw [foldrM_eq_head]
  change Aperture.PRA.head (foldrTable step z (S (pairN a w))) = _
  rw [foldr_table_S, headCons]
  change at2 step (Aperture.PRA.head (consN a w))
    (valAtM (pairN a w ⊖ₚ tail (consN a w)) (foldrTable step z (pairN a w))) = _
  rw [headCons, tailCons]
  have hl : valAtM (pairN a w ⊖ₚ w) (foldrTable step z (pairN a w)) = foldrM step w z := by
    rw [valAtM, foldrM_eq_head]
    have h := foldr_earlier step z w (pairN a w ⊖ₚ w)
    rw [invSub w (pairN a w) (sndSmall a w)] at h
    rw [h]
  rw [hl]

theorem foldrM_app (step : PR 2) (xs ys z : M) :
    foldrM step (app xs ys) z = foldrM step xs (foldrM step ys z) := by
  let f : PR 2 := two (foldrPR step) (two appPR (.proj 0) (one Aperture.Code.first (.proj 1)))
    (one Aperture.Code.second (.proj 1))
  let g : PR 2 := two (foldrPR step) (.proj 0)
    (two (foldrPR step) (one Aperture.Code.first (.proj 1)) (one Aperture.Code.second (.proj 1)))
  have fe : ∀ x : M, at2 f x (pairN ys z) = foldrM step (app x ys) z := by
    intro x
    unfold at2 f
    rw [twoE, twoE, oneE, oneE, Equations.proj, Equations.proj, fE, gE]
    have hp0 : push x (push (pairN ys z) Fin.elim0) 0 = x := rfl
    have hp1 : push x (push (pairN ys z) Fin.elim0) 1 = pairN ys z := rfl
    rw [hp0, hp1, fstPair, sndPair, app_exact]; rfl
  have ge : ∀ x : M, at2 g x (pairN ys z) = foldrM step x (foldrM step ys z) := by
    intro x
    unfold at2 g
    rw [twoE, twoE, oneE, oneE, Equations.proj, Equations.proj, fE, gE]
    have hp0 : push x (push (pairN ys z) Fin.elim0) 0 = x := rfl
    have hp1 : push x (push (pairN ys z) Fin.elim0) 1 = pairN ys z := rfl
    rw [hp0, hp1, fstPair, sndPair]; rfl
  have h := list_induction_eq f g (pairN ys z)
    (by rw [fe, ge, app_zero, foldrM_Z])
    (fun a w ih => by rw [fe, ge] at ih ⊢; rw [app_cons, foldrM_cons, foldrM_cons, ih])
    xs
  rwa [fe, ge] at h

/-! ### Coded Arg, Plan, V, Bill constructors and fixed combinators -/

def argSlotM (i : M) : M := node1M 0 i
def argUnitM : M := node0M 1
def argPairM (x y : M) : M := node2M 2 x y
def argFnM (p : M) : M := node1M 3 p
def argOneM (p x : M) : M := node2M 4 p x
def argTwoM (p x y : M) : M := node3M 5 p x y

def planStopM : M := node0M 6
def planReserveM (p : M) : M := node1M 7 p
def planBothM (flag p q : M) : M := node3M 8 flag p q
def planUseM (f x : M) : M := node2M 9 f x
def planPushM (x p : M) : M := node2M 10 x p
def planRouteM (is p : M) : M := node2M 11 is p
def planSplitM (p : M) : M := node1M 12 p

def valUnitM : M := Z
def valPairM (l r : M) : M := node2M 1 l r
def valFnM (p g : M) : M := node2M 2 p g

def billZeroM : M := Z
def billCapM (b : M) : M := node1M 1 b
def billBothM (flag b c : M) : M := node3M 2 flag b c
def billApplyM (f x : M) : M := node2M 3 f x

theorem argSlotM_nz (i : M) : argSlotM i ≠ Z := node1M_ne_zero 0 i
theorem argUnitM_nz : (argUnitM : M) ≠ Z := node0M_ne_zero 1
theorem argPairM_nz (x y : M) : argPairM x y ≠ Z := node2M_ne_zero 2 x y
theorem argFnM_nz (p : M) : argFnM p ≠ Z := node1M_ne_zero 3 p
theorem argOneM_nz (p x : M) : argOneM p x ≠ Z := node2M_ne_zero 4 p x
theorem argTwoM_nz (p x y : M) : argTwoM p x y ≠ Z := node3M_ne_zero 5 p x y
theorem planStopM_nz : (planStopM : M) ≠ Z := node0M_ne_zero 6
theorem planReserveM_nz (p : M) : planReserveM p ≠ Z := node1M_ne_zero 7 p
theorem planBothM_nz (flag p q : M) : planBothM flag p q ≠ Z := node3M_ne_zero 8 flag p q
theorem planUseM_nz (f x : M) : planUseM f x ≠ Z := node2M_ne_zero 9 f x
theorem planPushM_nz (x p : M) : planPushM x p ≠ Z := node2M_ne_zero 10 x p
theorem planRouteM_nz (is p : M) : planRouteM is p ≠ Z := node2M_ne_zero 11 is p
theorem planSplitM_nz (p : M) : planSplitM p ≠ Z := node1M_ne_zero 12 p

/-- Fixed Bill combinators matching `StockSponsorWriter` and `StockSponsorContracts`. -/
def sendM : M := planUseM (argSlotM Z) (argSlotM O)
def takeM : M := planUseM (argSlotM O) (argSlotM Z)
def giveM (v : M) : M := argOneM sendM v
def denyOutM : M := planUseM (argSlotM O) (argOneM takeM (giveM (argSlotM Z)))
def affirmOutM : M := planUseM (giveM (argSlotM Z)) (argSlotM O)
def selectBodyM : M := planUseM (argSlotM O) (argOneM sendM (argSlotM Z))
def passLineM : M := planUseM (argSlotM O) (argSlotM (lit 2))
def useLineM : M := planUseM (giveM argUnitM) (argSlotM O)
def inspectPairM (flag : M) : M :=
  planSplitM (planBothM flag
    (planUseM (argSlotM Z) (argSlotM (lit 2)))
    (planUseM (argSlotM O) (argSlotM (lit 3))))

def stopVM : M := valFnM planStopM (consN valUnitM Z)
def outVM (x : M) : M := valFnM sendM (consN x Z)
def firstVM (x : M) : M := valFnM takeM (consN x Z)
def selectVM (p : M) : M := valFnM selectBodyM (consN p Z)
def passVM (p q : M) : M := valFnM passLineM (consN p (consN q Z))
def negOutVM (p : M) : M := valFnM denyOutM (consN p Z)
def posOutVM (q : M) : M := valFnM affirmOutM (consN q Z)
def requestVM (q : M) : M := valFnM sendM (consN q Z)
def useLineVM (q : M) : M := valFnM useLineM (consN q Z)
def sinkConjVM (flag a b : M) : M := valFnM (inspectPairM flag) (consN a (consN b Z))

theorem fillPR_argSlot (i g : M) : at2 fillPR (argSlotM i) g = valAtM i g := fillPR_slot i g
theorem fillPR_argUnit (g : M) : at2 fillPR argUnitM g = valUnitM := fillPR_unit g
theorem fillPR_argPair {a b : M} (ha : a ≠ Z) (hb : b ≠ Z) (g : M) :
    at2 fillPR (argPairM a b) g = valPairM (at2 fillPR a g) (at2 fillPR b g) := fillPR_pair ha hb g
theorem fillPR_argFn (p g : M) : at2 fillPR (argFnM p) g = valFnM p g := fillPR_fn p g
theorem fillPR_argOne (p : M) {x : M} (hx : x ≠ Z) (g : M) :
    at2 fillPR (argOneM p x) g = valFnM p (consN (at2 fillPR x g) Z) := fillPR_one p hx g
theorem fillPR_argTwo (p : M) {x y : M} (hx : x ≠ Z) (hy : y ≠ Z) (g : M) :
    at2 fillPR (argTwoM p x y) g = valFnM p (consN (at2 fillPR x g) (consN (at2 fillPR y g) Z)) :=
  fillPR_two p hx hy g
theorem fillPR_planStop (g : M) : at2 fillPR planStopM g = billZeroM := fillPR_stop g
theorem fillPR_planReserve {p : M} (hp : p ≠ Z) (g : M) :
    at2 fillPR (planReserveM p) g = billCapM (at2 fillPR p g) := fillPR_reserve hp g
theorem fillPR_planBoth (flag : M) {p q : M} (hp : p ≠ Z) (hq : q ≠ Z) (g : M) :
    at2 fillPR (planBothM flag p q) g = billBothM flag (at2 fillPR p g) (at2 fillPR q g) :=
  fillPR_both flag hp hq g
theorem fillPR_planUse {f x : M} (hf : f ≠ Z) (hx : x ≠ Z) (g : M) :
    at2 fillPR (planUseM f x) g = billApplyM (at2 fillPR f g) (at2 fillPR x g) := fillPR_use hf hx g
theorem fillPR_planPush {x p : M} (hx : x ≠ Z) (hp : p ≠ Z) (g : M) :
    at2 fillPR (planPushM x p) g = at2 fillPR p (consN (at2 fillPR x g) g) := fillPR_push hx hp g
theorem fillPR_planRoute (is : M) {p : M} (hp : p ≠ Z) (g : M) :
    at2 fillPR (planRouteM is p) g = at2 fillPR p (selectRowsM is g) := fillPR_route is hp g
theorem fillPR_planSplit_pair {p : M} (hp : p ≠ Z) (u v g : M) :
    at2 fillPR (planSplitM p) (consN (valPairM u v) g) = at2 fillPR p (consN u (consN v g)) :=
  fillPR_split_pair hp u v g

/-! ### Exact `fillPR` laws for all fixed combinators -/

theorem fillPR_give {v : M} (hv : v ≠ Z) (g : M) :
    at2 fillPR (giveM v) g = outVM (at2 fillPR v g) :=
  fillPR_argOne sendM hv g

theorem fillPR_send (x y g : M) :
    at2 fillPR sendM (consN x (consN y g)) = billApplyM x y := by
  unfold sendM
  rw [fillPR_planUse (argSlotM_nz Z) (argSlotM_nz O), fillPR_argSlot, fillPR_argSlot,
    valAtM_cons_Z, O, valAtM_cons_S, valAtM_cons_Z]

theorem fillPR_take (x y g : M) :
    at2 fillPR takeM (consN x (consN y g)) = billApplyM y x := by
  unfold takeM
  rw [fillPR_planUse (argSlotM_nz O) (argSlotM_nz Z), fillPR_argSlot, fillPR_argSlot,
    valAtM_cons_Z, O, valAtM_cons_S, valAtM_cons_Z]

theorem fillPR_denyOut (x y g : M) :
    at2 fillPR denyOutM (consN x (consN y g)) = billApplyM y (firstVM (outVM x)) := by
  unfold denyOutM giveM
  rw [fillPR_planUse (argSlotM_nz O) (argOneM_nz takeM _),
    fillPR_argSlot, fillPR_argOne takeM (argOneM_nz sendM _), fillPR_argOne sendM (argSlotM_nz Z),
    fillPR_argSlot, valAtM_cons_Z, O, valAtM_cons_S, valAtM_cons_Z]
  rfl

theorem fillPR_affirmOut (x y g : M) :
    at2 fillPR affirmOutM (consN x (consN y g)) = billApplyM (outVM x) y := by
  unfold affirmOutM giveM
  rw [fillPR_planUse (argOneM_nz sendM _) (argSlotM_nz O),
    fillPR_argOne sendM (argSlotM_nz Z), fillPR_argSlot, fillPR_argSlot,
    valAtM_cons_Z, O, valAtM_cons_S, valAtM_cons_Z]
  rfl

theorem fillPR_selectBody (x y g : M) :
    at2 fillPR selectBodyM (consN x (consN y g)) = billApplyM y (outVM x) := by
  unfold selectBodyM
  rw [fillPR_planUse (argSlotM_nz O) (argOneM_nz sendM _),
    fillPR_argSlot, fillPR_argOne sendM (argSlotM_nz Z), fillPR_argSlot,
    valAtM_cons_Z, O, valAtM_cons_S, valAtM_cons_Z]
  rfl

theorem fillPR_passLine (x y z g : M) :
    at2 fillPR passLineM (consN x (consN y (consN z g))) = billApplyM y z := by
  unfold passLineM
  rw [fillPR_planUse (argSlotM_nz O) (argSlotM_nz (lit 2)), fillPR_argSlot, fillPR_argSlot,
    O, lit_succ 1, lit_succ 0, lit_zero,
    valAtM_cons_S, valAtM_cons_Z, valAtM_cons_S, valAtM_cons_S, valAtM_cons_Z]

theorem fillPR_useLine (x y g : M) :
    at2 fillPR useLineM (consN x (consN y g)) = billApplyM (outVM valUnitM) y := by
  unfold useLineM giveM
  rw [fillPR_planUse (argOneM_nz sendM _) (argSlotM_nz O),
    fillPR_argOne sendM argUnitM_nz, fillPR_argUnit, fillPR_argSlot,
    O, valAtM_cons_S, valAtM_cons_Z]
  rfl

theorem fillPR_inspectPair (flag u v a b g : M) :
    at2 fillPR (inspectPairM flag) (consN (valPairM u v) (consN a (consN b g))) =
      billBothM flag (billApplyM u a) (billApplyM v b) := by
  unfold inspectPairM
  rw [fillPR_planSplit_pair (planBothM_nz flag _ _),
    fillPR_planBoth flag (planUseM_nz _ _) (planUseM_nz _ _),
    fillPR_planUse (argSlotM_nz Z) (argSlotM_nz (lit 2)),
    fillPR_planUse (argSlotM_nz O) (argSlotM_nz (lit 3)),
    fillPR_argSlot, fillPR_argSlot, fillPR_argSlot, fillPR_argSlot,
    valAtM_cons_Z, O, lit_succ 2, lit_succ 1, lit_succ 0, lit_zero]
  simp only [valAtM_cons_S, valAtM_cons_Z]

/-! ### Exact `lineArgs` and `pendingLines` laws in arbitrary PRA models -/

private def constPR {k : Nat} (n : Nat) : PR k :=
  StockIndexedUnifiedPRPaintThin.constant n

private def node0PR {k : Nat} (tag : Nat) : PR k :=
  pushPR (constPR tag) .zero

private def node1PR {k : Nat} (tag : Nat) (x : PR k) : PR k :=
  pushPR (constPR tag) (pushPR x .zero)

private def node2PR {k : Nat} (tag : Nat) (x y : PR k) : PR k :=
  pushPR (constPR tag) (pushPR x (pushPR y .zero))

private def node3PR {k : Nat} (tag : Nat) (x y z : PR k) : PR k :=
  pushPR (constPR tag) (pushPR x (pushPR y (pushPR z .zero)))

private def passLinePR {k : Nat} : PR k :=
  node2PR 9 (node1PR 0 (constPR 1)) (node1PR 0 (constPR 2))

private theorem passLineE {k : Nat} (a : Fin k → M) : eval (passLinePR (k := k)) a = passLineM := by
  unfold passLinePR node2PR node1PR constPR
  simp only [push_model, StockWordFields.const_model, Equations.zero]
  rfl

def lineArgsStepPR : PR 2 :=
  node3PR 5 passLinePR (node1PR 0 (.proj 0)) (.proj 1)

def lineArgsPR : PR 2 := foldrPR lineArgsStepPR

def lineArgsM (xs q : M) : M := foldrM lineArgsStepPR xs q

theorem lineArgsM_Z (q : M) : lineArgsM Z q = q := foldrM_Z _ _

theorem lineArgsM_cons (i xs q : M) :
    lineArgsM (consN i xs) q = argTwoM passLineM (argSlotM i) (lineArgsM xs q) := by
  unfold lineArgsM
  rw [foldrM_cons]
  unfold at2 lineArgsStepPR node3PR node1PR constPR
  simp only [push_model, StockWordFields.const_model, passLineE, Equations.zero, Equations.proj]
  rfl

theorem lineArgsM_ne_zero (xs : M) {q : M} (hq : q ≠ Z) : lineArgsM xs q ≠ Z := by
  by_cases hz : xs = Z
  · rw [hz, lineArgsM_Z]; exact hq
  · rw [← cons_eta xs hz, lineArgsM_cons]; exact argTwoM_nz _ _ _

def pendingStepPR : PR 2 :=
  let i := PR.proj 0
  let st := PR.proj 1
  let g := one Aperture.Code.first st
  let q := one Aperture.Code.second st
  pair g (node2PR 2 passLinePR (pushPR (valuePR i g) (pushPR q .zero)))

def pendingLinesPR : PR 3 :=
  one Aperture.Code.second (two (foldrPR pendingStepPR) (.proj 2) (pair (.proj 0) (.proj 1)))

def pendingLinesM (g q xs : M) : M :=
  G (foldrM pendingStepPR xs (pairN g q))

private theorem pendingStep_eval (i g q : M) :
    at2 pendingStepPR i (pairN g q) = pairN g (passVM (valAtM i g) q) := by
  unfold at2 pendingStepPR node2PR constPR
  have hp0 : push i (push (pairN g q) Fin.elim0) 0 = i := rfl
  have hp1 : push i (push (pairN g q) Fin.elim0) 1 = pairN g q := rfl
  simp only [pairE, push_model, StockWordFields.const_model, passLineE, value_model, oneE,
    Equations.zero, Equations.proj, hp0, hp1, fE, gE, fstPair, sndPair]
  rfl

private theorem foldr_pending_fst (g q xs : M) :
    F (foldrM pendingStepPR xs (pairN g q)) = g := by
  let f : PR 2 := one Aperture.Code.first (two (foldrPR pendingStepPR) (.proj 0) (.proj 1))
  let h : PR 2 := one Aperture.Code.first (.proj 1)
  have fe : ∀ x : M, at2 f x (pairN g q) = F (foldrM pendingStepPR x (pairN g q)) := by
    intro x; unfold at2 f
    rw [oneE, twoE, Equations.proj, Equations.proj, fE]; rfl
  have he : ∀ x : M, at2 h x (pairN g q) = g := by
    intro x; unfold at2 h
    rw [oneE, Equations.proj, fE]
    change F (pairN g q) = g; rw [fstPair]
  have res := list_induction_eq f h (pairN g q)
    (by rw [fe, he, foldrM_Z, fstPair])
    (fun a w ih => by
      rw [fe, he] at ih ⊢
      rw [foldrM_cons]
      have hpair : foldrM pendingStepPR w (pairN g q) =
          pairN g (G (foldrM pendingStepPR w (pairN g q))) := by
        conv => lhs; rw [← StockPairRaw.pair_eta (foldrM pendingStepPR w (pairN g q))]
        rw [ih]
      rw [hpair, pendingStep_eval, fstPair])
    xs
  rwa [fe, he] at res

theorem pendingLinesM_Z (g q : M) : pendingLinesM g q Z = q := by
  rw [pendingLinesM, foldrM_Z, sndPair]

theorem pendingLinesM_cons (g q i xs : M) :
    pendingLinesM g q (consN i xs) = passVM (valAtM i g) (pendingLinesM g q xs) := by
  unfold pendingLinesM
  rw [foldrM_cons]
  have hpair : foldrM pendingStepPR xs (pairN g q) =
      pairN g (G (foldrM pendingStepPR xs (pairN g q))) := by
    conv => lhs; rw [← StockPairRaw.pair_eta (foldrM pendingStepPR xs (pairN g q))]
    rw [foldr_pending_fst g q xs]
  conv => lhs; arg 1; arg 3; rw [hpair]
  rw [pendingStep_eval, sndPair]

theorem pendingLinesM_app (g q xs ys : M) :
    pendingLinesM g q (app xs ys) = pendingLinesM g (pendingLinesM g q ys) xs := by
  unfold pendingLinesM
  rw [foldrM_app]
  have hpair : foldrM pendingStepPR ys (pairN g q) =
      pairN g (G (foldrM pendingStepPR ys (pairN g q))) := by
    conv => lhs; rw [← StockPairRaw.pair_eta (foldrM pendingStepPR ys (pairN g q))]
    rw [foldr_pending_fst g q ys]
  conv => lhs; arg 1; arg 3; rw [hpair]

theorem fillPR_lineArgs (xs : M) {q : M} (hq : q ≠ Z) (g : M) :
    at2 fillPR (lineArgsM xs q) g = pendingLinesM g (at2 fillPR q g) xs := by
  let f : PR 2 := two fillPR
    (two lineArgsPR (.proj 0) (one Aperture.Code.first (.proj 1)))
    (one Aperture.Code.second (.proj 1))
  let h : PR 2 := one Aperture.Code.second
    (two (foldrPR pendingStepPR) (.proj 0)
      (pair (one Aperture.Code.second (.proj 1))
        (two fillPR (one Aperture.Code.first (.proj 1)) (one Aperture.Code.second (.proj 1)))))
  have fe : ∀ x : M, at2 f x (pairN q g) = at2 fillPR (lineArgsM x q) g := by
    intro x; unfold at2 f
    have hp0 : push x (push (pairN q g) Fin.elim0) 0 = x := rfl
    have hp1 : push x (push (pairN q g) Fin.elim0) 1 = pairN q g := rfl
    rw [twoE, twoE, oneE, oneE, Equations.proj, Equations.proj, hp0, hp1, fE, gE, fstPair, sndPair]
    rfl
  have he : ∀ x : M, at2 h x (pairN q g) = pendingLinesM g (at2 fillPR q g) x := by
    intro x; unfold at2 h
    have hp0 : push x (push (pairN q g) Fin.elim0) 0 = x := rfl
    have hp1 : push x (push (pairN q g) Fin.elim0) 1 = pairN q g := rfl
    rw [oneE, twoE, pairE, oneE, twoE, oneE, oneE, Equations.proj, Equations.proj, hp0, hp1,
      gE, fE, gE, fstPair, sndPair]
    rfl
  have res := list_induction_eq f h (pairN q g)
    (by rw [fe, he, lineArgsM_Z, pendingLinesM_Z])
    (fun i w ih => by
      rw [fe, he] at ih ⊢
      rw [lineArgsM_cons, pendingLinesM_cons,
        fillPR_argTwo passLineM (argSlotM_nz i) (lineArgsM_ne_zero w hq),
        fillPR_argSlot, ih]
      rfl)
    xs
  rwa [fe, he] at res

/-! ### All 10 `exec` instruction `fillPR` equations in arbitrary PRA models -/

def thinM (is p : M) : M := planReserveM (planRouteM is p)
def cutM (l r : M) : M := planReserveM (planPushM (argFnM l) r)
def splitAtM (i p : M) : M := planReserveM (planUseM (argSlotM i) (argFnM (planSplitM p)))
def offerM (i l r : M) : M :=
  planReserveM (planUseM (giveM (argPairM (argFnM l) (argFnM r))) (argSlotM i))
def familyM (i p : M) : M := planReserveM (planUseM (giveM (argFnM p)) (argSlotM i))
def extendM (i method body : M) : M :=
  planReserveM (planPushM (argOneM method (argSlotM i)) body)
def aliasAtM (i p : M) : M := planReserveM (planPushM (argSlotM i) p)
def haltAtM (i : M) : M := planReserveM (planUseM (argSlotM i) (argOneM planStopM argUnitM))
def linkM (i j : M) : M := planReserveM (planUseM (argSlotM i) (argSlotM j))
def chargeLineM (xs q : M) : M := planReserveM (planUseM (lineArgsM xs q) argUnitM)

theorem fillPR_thin (is : M) {p : M} (hp : p ≠ Z) (g : M) :
    at2 fillPR (thinM is p) g = billCapM (at2 fillPR p (selectRowsM is g)) := by
  unfold thinM
  rw [fillPR_planReserve (planRouteM_nz is p), fillPR_planRoute is hp g]

theorem fillPR_cut (l : M) {r : M} (hr : r ≠ Z) (g : M) :
    at2 fillPR (cutM l r) g = billCapM (at2 fillPR r (consN (valFnM l g) g)) := by
  unfold cutM
  rw [fillPR_planReserve (planPushM_nz _ r), fillPR_planPush (argFnM_nz l) hr g, fillPR_argFn]

theorem fillPR_splitAt (i p g : M) :
    at2 fillPR (splitAtM i p) g = billCapM (billApplyM (valAtM i g) (valFnM (planSplitM p) g)) := by
  unfold splitAtM
  rw [fillPR_planReserve (planUseM_nz _ _), fillPR_planUse (argSlotM_nz i) (argFnM_nz _),
    fillPR_argSlot, fillPR_argFn]

theorem fillPR_offer (i l r g : M) :
    at2 fillPR (offerM i l r) g =
      billCapM (billApplyM (outVM (valPairM (valFnM l g) (valFnM r g))) (valAtM i g)) := by
  unfold offerM giveM
  rw [fillPR_planReserve (planUseM_nz _ _), fillPR_planUse (argOneM_nz _ _) (argSlotM_nz i),
    fillPR_argOne sendM (argPairM_nz _ _), fillPR_argPair (argFnM_nz l) (argFnM_nz r),
    fillPR_argFn, fillPR_argFn, fillPR_argSlot]; rfl

theorem fillPR_family (i p g : M) :
    at2 fillPR (familyM i p) g = billCapM (billApplyM (outVM (valFnM p g)) (valAtM i g)) := by
  unfold familyM giveM
  rw [fillPR_planReserve (planUseM_nz _ _), fillPR_planUse (argOneM_nz _ _) (argSlotM_nz i),
    fillPR_argOne sendM (argFnM_nz p), fillPR_argFn, fillPR_argSlot]; rfl

theorem fillPR_extend (i method : M) {body : M} (hb : body ≠ Z) (g : M) :
    at2 fillPR (extendM i method body) g =
      billCapM (at2 fillPR body (consN (valFnM method (consN (valAtM i g) Z)) g)) := by
  unfold extendM
  rw [fillPR_planReserve (planPushM_nz _ body), fillPR_planPush (argOneM_nz method _) hb g,
    fillPR_argOne method (argSlotM_nz i), fillPR_argSlot]

theorem fillPR_aliasAt (i : M) {p : M} (hp : p ≠ Z) (g : M) :
    at2 fillPR (aliasAtM i p) g = billCapM (at2 fillPR p (consN (valAtM i g) g)) := by
  unfold aliasAtM
  rw [fillPR_planReserve (planPushM_nz _ p), fillPR_planPush (argSlotM_nz i) hp g, fillPR_argSlot]

theorem fillPR_haltAt (i g : M) :
    at2 fillPR (haltAtM i) g = billCapM (billApplyM (valAtM i g) stopVM) := by
  unfold haltAtM
  rw [fillPR_planReserve (planUseM_nz _ _), fillPR_planUse (argSlotM_nz i) (argOneM_nz _ _),
    fillPR_argSlot, fillPR_argOne planStopM argUnitM_nz, fillPR_argUnit]; rfl

theorem fillPR_link (i j g : M) :
    at2 fillPR (linkM i j) g = billCapM (billApplyM (valAtM i g) (valAtM j g)) := by
  unfold linkM
  rw [fillPR_planReserve (planUseM_nz _ _), fillPR_planUse (argSlotM_nz i) (argSlotM_nz j),
    fillPR_argSlot, fillPR_argSlot]

theorem fillPR_chargeLine (xs : M) {q : M} (hq : q ≠ Z) (g : M) :
    at2 fillPR (chargeLineM xs q) g =
      billCapM (billApplyM (pendingLinesM g (at2 fillPR q g) xs) valUnitM) := by
  unfold chargeLineM
  rw [fillPR_planReserve (planUseM_nz _ _),
    fillPR_planUse (lineArgsM_ne_zero xs hq) argUnitM_nz,
    fillPR_lineArgs xs hq g, fillPR_argUnit]

/-! ### Exact 1-, 2-, and 3-step `withdrawM` debit laws in arbitrary PRA models -/

private theorem withdrawM_two (b : M) :
    withdrawM (lit 2) b = at1 nextOptPR (at1 nextPR b) := by
  rw [lit_succ 1, withdrawM_S, lit_succ 0, lit_zero, ← O, withdrawM_one]

private theorem withdrawM_three (b : M) :
    withdrawM (lit 3) b = at1 nextOptPR (at1 nextOptPR (at1 nextPR b)) := by
  rw [lit_succ 2, withdrawM_S, withdrawM_two]

theorem debit_cap (b : M) : withdrawM O (billCapM b) = S b := by
  rw [withdrawM_one, billCapM, nextPR_cap]

theorem debit_clos (p g q : M) :
    withdrawM O (billApplyM (valFnM p g) q) = S (at2 fillPR p (consN q g)) := by
  rw [withdrawM_one, billApplyM, valFnM, nextPR_apply_fn]

theorem debit_out (x y : M) :
    withdrawM O (billApplyM (outVM x) y) = S (billApplyM y x) := by
  rw [outVM, debit_clos, fillPR_send]

theorem debit_posOut (r q : M) :
    withdrawM O (billApplyM (posOutVM r) q) = S (billApplyM (outVM q) r) := by
  rw [posOutVM, debit_clos, fillPR_affirmOut]

theorem debit_specOut (p q : M) :
    withdrawM O (billApplyM (selectVM p) q) = S (billApplyM p (outVM q)) := by
  rw [selectVM, debit_clos, fillPR_selectBody]

theorem debit_line_takeLine (k : M) :
    withdrawM O (billApplyM (outVM valUnitM) k) = S (billApplyM k valUnitM) :=
  debit_out valUnitM k

theorem debit_arith_hyp (p q : M) :
    withdrawM O (billApplyM (passVM p q) valUnitM) = S (billApplyM p q) := by
  rw [passVM, debit_clos, fillPR_passLine]

theorem debit_retLine_use (q : M) :
    withdrawM O (billApplyM (useLineVM q) valUnitM) = S (billApplyM (outVM valUnitM) q) := by
  rw [useLineVM, debit_clos, fillPR_useLine]

theorem debit_pair_split (u v : M) {p : M} (hp : p ≠ Z) (g : M) :
    withdrawM (lit 2) (billApplyM (outVM (valPairM u v)) (valFnM (planSplitM p) g)) =
      S (at2 fillPR p (consN u (consN v g))) := by
  rw [withdrawM_two, billApplyM, outVM, valFnM, nextPR_apply_fn, fillPR_send, nextOptPR_S,
    billApplyM, valFnM, nextPR_apply_fn, planSplitM, valPairM, fillPR_split_pair hp]

theorem debit_deny_affirm (q p : M) :
    withdrawM (lit 2) (billApplyM (outVM q) (firstVM p)) = S (billApplyM p q) := by
  rw [withdrawM_two, billApplyM, outVM, valFnM, nextPR_apply_fn, fillPR_send, nextOptPR_S,
    billApplyM, firstVM, valFnM, nextPR_apply_fn, fillPR_take]

theorem debit_core_negOut (u r : M) :
    withdrawM (lit 2) (billApplyM (outVM u) (negOutVM r)) = S (billApplyM r (firstVM (outVM u))) := by
  rw [withdrawM_two, billApplyM, outVM, valFnM, nextPR_apply_fn, fillPR_send, nextOptPR_S,
    billApplyM, negOutVM, valFnM, nextPR_apply_fn, fillPR_denyOut]; rfl

theorem debit_family_request (p g q : M) :
    withdrawM (lit 3) (billApplyM (outVM (valFnM p g)) (requestVM q)) =
      S (at2 fillPR p (consN q g)) := by
  rw [withdrawM_three, billApplyM, outVM, valFnM, nextPR_apply_fn, fillPR_send, nextOptPR_S,
    billApplyM, requestVM, valFnM, nextPR_apply_fn, fillPR_send, nextOptPR_S,
    billApplyM, valFnM, nextPR_apply_fn]

theorem debit_pair_sink (u v flag a b : M) :
    withdrawM (lit 3) (billApplyM (outVM (valPairM u v)) (sinkConjVM flag a b)) =
      S (Aperture.PRA.cond flag (billApplyM u a) (billApplyM v b)) := by
  rw [withdrawM_three, billApplyM, outVM, valFnM, nextPR_apply_fn, fillPR_send, nextOptPR_S,
    billApplyM, sinkConjVM, valFnM, nextPR_apply_fn, fillPR_inspectPair, nextOptPR_S,
    billBothM, nextPR_both]

theorem debit_pair_sink_left (u v a b : M) :
    withdrawM (lit 3) (billApplyM (outVM (valPairM u v)) (sinkConjVM Z a b)) =
      S (billApplyM u a) := by
  rw [debit_pair_sink, condZ]

theorem debit_pair_sink_right (u v : M) {flag : M} (h : flag ≠ Z) (a b : M) :
    withdrawM (lit 3) (billApplyM (outVM (valPairM u v)) (sinkConjVM flag a b)) =
      S (billApplyM v b) := by
  rw [debit_pair_sink, condNZ h]

#print axioms strong_induction
#print axioms list_induction_eq
#print axioms app_assoc
#print axioms foldrM_app
#print axioms fillPR_lineArgs
#print axioms pendingLinesM_app
#print axioms fillPR_thin
#print axioms fillPR_cut
#print axioms fillPR_splitAt
#print axioms fillPR_offer
#print axioms fillPR_family
#print axioms fillPR_extend
#print axioms fillPR_aliasAt
#print axioms fillPR_haltAt
#print axioms fillPR_link
#print axioms fillPR_chargeLine
#print axioms debit_cap
#print axioms debit_clos
#print axioms debit_posOut
#print axioms debit_specOut
#print axioms debit_line_takeLine
#print axioms debit_arith_hyp
#print axioms debit_retLine_use
#print axioms debit_pair_split
#print axioms debit_deny_affirm
#print axioms debit_core_negOut
#print axioms debit_family_request
#print axioms debit_pair_sink

end StockSponsor.PRA
