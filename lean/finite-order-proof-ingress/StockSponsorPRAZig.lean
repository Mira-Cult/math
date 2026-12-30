import StockSponsorPRATerminal
import SourceProofTransport.Indexed.StockIndexedUnifiedPRRawPlug

/-!
**Search terms** · arbitrary PRA model | StockLeftFold out_app | rootBeta |
deterministic Path | Zig | Valley | rigidEq | toRigid | nearAmbient rigidity

Proves in every PRA model `[Ops M] [Model M]`:
1. `lenPR_le`, `run_tail_len`, `len_run_tail`, and `out_app`
   (`StockLeftFold.out step (app p q) init = out step q (out step p init)`).
2. Generic deterministic `Path` and `Zig` checkers (`pathOk`, `zigOk`) with
   `pathOk_rigid`, `pathOk_append`, `pathOk_last`, `zigOk_append`, `zigOk_reverse`.
3. PR-computable `valleyPR` and `zig_valley`, yielding `zig_toRigid` and
   `zig_rigidEq` for any partial PR function `f : PR 1`.
4. Exact `rootBetaPR` (using `StockIndexedUnifiedPRRawPlug.plugPR`) with
   rigidity on all non-beta constructors and `nearAmbient_rigid` in any bad roof.
-/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.PRA
open Aperture.Bridge (PR)
open Aperture.Code (one two inc pred chooseZero add sub eqIf ltIf pair first second hd tl)
open Aperture.PRA
open Aperture.PRA.StockPairRaw (cons_eta head_zero tail_zero)
open Aperture.PRA.StockLeftFold (advance scan step_eval state_step exhausted padded out_zero out_cons)
open Aperture.PRA.StockRawAppend (tail_commute tail_remove app appPR app_exact app_zero app_cons)
open StockIndexedUnifiedPRScaffold (tailPR)
open StockIndexedUnifiedPRPaint (pushPR)
open StockIndexedUnifiedPRRawRoles (lenPR)
open StockIndexedUnifiedPRArithmetic (field matchTag)
open StockIndexedUnifiedPRRawPlug (plugPR)

attribute [local instance] Classical.propDecidable

variable {M : Type} [Ops M] [Model M]

/-! ### `lenPR`, `run tailPR`, and `StockLeftFold.out_app` in arbitrary PRA models -/

theorem lenPR_le (w : M) : at1 lenPR w ≤ₚ w := by
  let q : PR 2 := sub (one lenPR (.proj 0)) (.proj 0)
  have hq : ∀ x : M, at2 q x Z = Z ↔ at1 lenPR x ≤ₚ x := by
    intro x; unfold at2 q; rw [subE, oneE, Equations.proj]; rfl
  have hall := strong_induction q Z (fun x ih => by
    rw [hq]
    by_cases hz : x = Z
    · rw [hz, lenPR_Z]; exact leR Z
    · have hlt : tail x <ₚ x := by
        have hs : S (tail x) ≤ₚ S (pairN (Aperture.PRA.head x) (tail x)) := leSucc (sndSmall _ _)
        change S (tail x) ≤ₚ consN (Aperture.PRA.head x) (tail x) at hs
        rwa [cons_eta x hz] at hs
      have hih : at1 lenPR (tail x) ≤ₚ tail x := (hq (tail x)).mp (ih (tail x) hlt)
      conv => lhs; rw [← cons_eta x hz, lenPR_cons]
      exact leTrans (leSucc hih) hlt) w
  exact (hq w).mp hall

theorem len_run_tail (w k : M) :
    at1 lenPR (run tailPR k w) = at1 lenPR w ⊖ₚ k := by
  refine Model.induction (fun i => at1 lenPR (run tailPR i w) = at1 lenPR w ⊖ₚ i)
    (by unfold run; pra_matrix) ?_ ?_ k
  · rw [runZ, subZ]
  · intro i ih
    rw [runS, StockWordFields.tail_model, subS, ← ih]
    by_cases hz : run tailPR i w = Z
    · rw [hz, tail_zero, lenPR_Z, predZ]
    · conv => rhs; rw [← cons_eta (run tailPR i w) hz, lenPR_cons, predS]

theorem run_tail_len (w : M) : run tailPR (at1 lenPR w) w = Z := by
  have hlen : at1 lenPR (run tailPR (at1 lenPR w) w) = Z := by
    rw [len_run_tail, subSelf]
  by_cases hz : run tailPR (at1 lenPR w) w = Z
  · exact hz
  · exfalso
    rw [← cons_eta _ hz, lenPR_cons] at hlen
    exact Equations.nz _ hlen

theorem run_tail_ne_zero {w k : M} (hlt : k <ₚ at1 lenPR w) : run tailPR k w ≠ Z := by
  intro hz
  have hlen := len_run_tail w k
  rw [hz, lenPR_Z] at hlen
  have hsub : at1 lenPR w ⊖ₚ k = S (at1 lenPR w ⊖ₚ S k) := sub_pred_of_lt hlt
  rw [hsub] at hlen
  exact Equations.nz _ hlen.symm

theorem scan_fst (step : PR 2) (k w a : M) :
    F (scan step k w a) = run tailPR k w := by
  refine Model.induction (fun i => F (scan step i w a) = run tailPR i w)
    (by unfold scan run F; pra_matrix) ?_ ?_ k
  · rw [scan, runZ, fstPair, runZ]
  · intro i ih
    rw [state_step, runS, StockWordFields.tail_model, ← ih]
    by_cases hz : F (scan step i w a) = Z
    · rw [hz, condZ, hz, tail_zero]
    · rw [condNZ hz, fstPair]

theorem scan_padded_at_len (step : PR 2) (w a : M) :
    scan step (at1 lenPR w) w a = scan step w w a := by
  have hfz : F (scan step (at1 lenPR w) w a) = Z := by
    rw [scan_fst, run_tail_len]
  have hp := pad rfl (show at1 (advance step) (scan step (at1 lenPR w) w a) =
    scan step (at1 lenPR w) w a by rw [step_eval, hfz, condZ]) (lenPR_le w)
  exact hp.symm

theorem out_eq_len (step : PR 2) (w a : M) :
    StockLeftFold.out step w a = G (scan step (at1 lenPR w) w a) := by
  rw [StockLeftFold.out, scan_padded_at_len]

theorem scan_app_prefix (step : PR 2) (p q a k : M) (hle : k ≤ₚ at1 lenPR p) :
    scan step k (app p q) a = pairN (app (F (scan step k p a)) q) (G (scan step k p a)) := by
  refine Model.induction (fun i => i ≤ₚ at1 lenPR p →
    scan step i (app p q) a = pairN (app (F (scan step i p a)) q) (G (scan step i p a)))
    (by unfold LEq scan run F G; simp only [← app_exact]; unfold pairN; pra_matrix) ?_ ?_ k hle
  · intro _; rw [scan, scan, runZ, runZ, fstPair, sndPair]
  · intro i ih hSi
    have hi : i ≤ₚ at1 lenPR p := leTrans (leStep i) hSi
    have hih := ih hi
    have hnz : F (scan step i p a) ≠ Z := by
      rw [scan_fst]; exact run_tail_ne_zero hSi
    let hdP := Aperture.PRA.head (F (scan step i p a))
    let tlP := tail (F (scan step i p a))
    have hcons : F (scan step i p a) = consN hdP tlP := (cons_eta _ hnz).symm
    have hneApp : app (F (scan step i p a)) q ≠ Z := by
      rw [hcons, app_cons]; exact Equations.nz _
    rw [state_step, state_step, hih, fstPair, sndPair, condNZ hneApp, condNZ hnz, fstPair, sndPair]
    rw [hcons, app_cons, headCons, tailCons, headCons, tailCons]

theorem out_app (step : PR 2) (p q a : M) :
    StockLeftFold.out step (app p q) a = StockLeftFold.out step q (StockLeftFold.out step p a) := by
  let L := at1 lenPR p
  have h1 : scan step L (app p q) a = pairN q (StockLeftFold.out step p a) := by
    rw [scan_app_prefix step p q a L (leR L), scan_fst, run_tail_len, app_zero, out_eq_len]
  have h2 : scan step (L ⊕ₚ q) (app p q) a = scan step q q (StockLeftFold.out step p a) := by
    unfold scan; rw [runPlus, ← scan, h1]
  have hfz : F (scan step (L ⊕ₚ q) (app p q) a) = Z := by
    rw [h2]; exact exhausted step q (StockLeftFold.out step p a)
  have hfreeze : at1 (advance step) (scan step (L ⊕ₚ q) (app p q) a) =
      scan step (L ⊕ₚ q) (app p q) a := by
    rw [step_eval, hfz, condZ]
  have hfreeze2 : at1 (advance step) (scan step (app p q) (app p q) a) =
      scan step (app p q) (app p q) a := by
    rw [step_eval, exhausted step (app p q) a, condZ]
  have heq : scan step (app p q) (app p q) a = scan step (L ⊕ₚ q) (app p q) a := by
    rcases leOrLt (L ⊕ₚ q) (app p q) with hle | hlt
    · exact pad rfl hfreeze hle
    · exact (pad rfl hfreeze2 (leTrans (leStep _) hlt)).symm
  rw [StockLeftFold.out, heq, h2]; rfl

/-! ### Deterministic `Path` for any partial PR step `f : PR 1` -/

def pathStepPR (f : PR 1) : PR 2 :=
  let st := PR.proj 0
  let y := PR.proj 1
  let ok := one Aperture.Code.first st
  let cur := one Aperture.Code.second st
  chooseZero ok (pair .zero .zero)
    (eqIf (one f cur) (inc y) (pair (inc .zero) y) (pair .zero .zero))

def pathEndPR (f : PR 1) : PR 2 :=
  one Aperture.Code.second
    (two (Aperture.Code.iterate (advance (pathStepPR f)))
      (.proj 0) (pair (.proj 0) (pair (inc .zero) (.proj 1))))

def pathEndM (f : PR 1) (p a : M) : M := StockLeftFold.out (pathStepPR f) p (pairN O a)

def pathOk (f : PR 1) (p a b : M) : Prop := pathEndM f p a = pairN O b

theorem pathEndM_exact (f : PR 1) (p a : M) :
    at2 (pathEndPR f) p a = pathEndM f p a := by
  unfold at2 pathEndPR pathEndM StockLeftFold.out scan
  rw [oneE, twoE, pairE, pairE, incE, Equations.proj, Equations.proj, Equations.zero, gE]
  rfl

private theorem pathStep_bad (f : PR 1) (y : M) :
    at2 (pathStepPR f) (pairN Z Z) y = pairN Z Z := by
  unfold at2 pathStepPR
  have hp0 : push (pairN Z Z) (push y Fin.elim0) 0 = pairN Z Z := rfl
  rw [chooseE, oneE, Equations.proj, hp0, fE, fstPair, condZ, pairE, Equations.zero]

private theorem pathStep_ok (f : PR 1) (cur y : M) :
    at2 (pathStepPR f) (pairN O cur) y =
      if at1 f cur = S y then pairN O y else pairN Z Z := by
  unfold at2 pathStepPR
  have hp0 : push (pairN O cur) (push y Fin.elim0) 0 = pairN O cur := rfl
  have hp1 : push (pairN O cur) (push y Fin.elim0) 1 = y := rfl
  rw [chooseE, oneE, Equations.proj, hp0, fE, fstPair, condNZ oneNeZero]
  by_cases h : at1 f cur = S y
  · rw [eqIfSame _ _ _ _ _ (by rw [oneE, oneE, incE, Equations.proj, Equations.proj, hp0, hp1, gE, sndPair]; exact h),
      ite_eq_left h, pairE, incE, Equations.zero, Equations.proj, hp1]; rfl
  · rw [eqIfDiff _ _ _ _ _ (by rw [oneE, oneE, incE, Equations.proj, Equations.proj, hp0, hp1, gE, sndPair]; exact h),
      ite_eq_right h, pairE, Equations.zero]

private theorem out_path_bad (f : PR 1) (p : M) :
    StockLeftFold.out (pathStepPR f) p (pairN Z Z) = pairN Z Z := by
  let gPR : PR 2 := one Aperture.Code.second
    (two (Aperture.Code.iterate (advance (pathStepPR f)))
      (.proj 0) (pair (.proj 0) (.proj 1)))
  have ge : ∀ x : M, at2 gPR x (pairN Z Z) = StockLeftFold.out (pathStepPR f) x (pairN Z Z) := by
    intro x; unfold at2 gPR StockLeftFold.out scan
    rw [oneE, twoE, pairE, Equations.proj, Equations.proj, gE]; rfl
  have he : ∀ x : M, at2 (.proj 1) x (pairN Z Z) = pairN Z Z := fun x => by
    unfold at2; rw [Equations.proj]; rfl
  have res := list_induction_eq gPR (.proj 1) (pairN Z Z)
    (by rw [ge, he, out_zero])
    (fun y ys ih => by rw [ge, he] at ih ⊢; rw [out_cons, pathStep_bad, ih])
    p
  rwa [ge, he] at res

theorem pathEndM_Z (f : PR 1) (a : M) : pathEndM f Z a = pairN O a := out_zero _ _

theorem pathEndM_cons (f : PR 1) (y p a : M) :
    pathEndM f (consN y p) a =
      if at1 f a = S y then pathEndM f p y else pairN Z Z := by
  unfold pathEndM
  rw [out_cons, pathStep_ok]
  by_cases h : at1 f a = S y
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h, out_path_bad]

theorem pathOk_nil (f : PR 1) (a : M) : pathOk f Z a a := pathEndM_Z f a

theorem pathOk_cons {f : PR 1} {p a y b : M} (h : at1 f a = S y) (hp : pathOk f p y b) :
    pathOk f (consN y p) a b := by
  rw [pathOk, pathEndM_cons, ite_eq_left h]; exact hp

theorem pathOk_append {f : PR 1} {p q a b c : M}
    (hp : pathOk f p a b) (hq : pathOk f q b c) : pathOk f (app p q) a c := by
  rw [pathOk, pathEndM, out_app, ← pathEndM, hp]; exact hq

theorem pathOk_last {f : PR 1} {p a b c : M}
    (hp : pathOk f p a b) (h : at1 f b = S c) : pathOk f (app p (consN c Z)) a c :=
  pathOk_append hp (pathOk_cons h (pathOk_nil f c))

theorem pathOk_rigid {f : PR 1} {p a b : M} (hr : at1 f a = Z) (hp : pathOk f p a b) :
    a = b ∧ p = Z := by
  by_cases hz : p = Z
  · rw [hz, pathOk, pathEndM_Z] at hp
    have := congrArg G hp
    rw [sndPair, sndPair] at this
    exact ⟨this, hz⟩
  · rw [← cons_eta p hz, pathOk, pathEndM_cons, hr,
      ite_eq_right (Ne.symm (Equations.nz _))] at hp
    have := congrArg F hp
    rw [fstPair, fstPair] at this
    exact False.elim (zeroNeOne this)

/-! ### Generic `Zig`, PR `valleyPR`, `zig_valley`, `zig_toRigid`, and `zig_rigidEq` -/

/-- A zig step is `node2M dir x y`, where `dir = Z` means forward `f x = S y`
and `dir ≠ Z` means backward `f y = S x`. -/
def zigForthM (x y : M) : M := node2M 0 x y
def zigBackM (x y : M) : M := node2M 1 x y

def zigStepPR (f : PR 1) : PR 2 :=
  let st := PR.proj 0
  let s := PR.proj 1
  let ok := one Aperture.Code.first st
  let cur := one Aperture.Code.second st
  let dir := field s 0
  let x := field s 1
  let y := field s 2
  let bad := pair .zero .zero
  let good := pair (inc .zero) y
  chooseZero ok bad
    (eqIf cur x
      (chooseZero dir
        (eqIf (one f x) (inc y) good bad)
        (eqIf (one f y) (inc x) good bad))
      bad)

def zigEndPR (f : PR 1) : PR 2 :=
  one Aperture.Code.second
    (two (Aperture.Code.iterate (advance (zigStepPR f)))
      (.proj 0) (pair (.proj 0) (pair (inc .zero) (.proj 1))))

def zigEndM (f : PR 1) (z a : M) : M := StockLeftFold.out (zigStepPR f) z (pairN O a)

def zigOk (f : PR 1) (z a b : M) : Prop := zigEndM f z a = pairN O b

theorem zigEndM_exact (f : PR 1) (z a : M) :
    at2 (zigEndPR f) z a = zigEndM f z a := by
  unfold at2 zigEndPR zigEndM StockLeftFold.out scan
  rw [oneE, twoE, pairE, pairE, incE, Equations.proj, Equations.proj, Equations.zero, gE]
  rfl

private theorem zigStep_bad (f : PR 1) (s : M) :
    at2 (zigStepPR f) (pairN Z Z) s = pairN Z Z := by
  unfold at2 zigStepPR
  have hp0 : push (pairN Z Z) (push s Fin.elim0) 0 = pairN Z Z := rfl
  rw [chooseE, oneE, Equations.proj, hp0, fE, fstPair, condZ, pairE, Equations.zero]

private theorem zigStep_ok (f : PR 1) (cur s : M) :
    at2 (zigStepPR f) (pairN O cur) s =
      if cur = fieldM s 1 then
        if fieldM s 0 = Z then
          if at1 f (fieldM s 1) = S (fieldM s 2) then pairN O (fieldM s 2) else pairN Z Z
        else
          if at1 f (fieldM s 2) = S (fieldM s 1) then pairN O (fieldM s 2) else pairN Z Z
      else pairN Z Z := by
  unfold at2 zigStepPR
  have hp0 : push (pairN O cur) (push s Fin.elim0) 0 = pairN O cur := rfl
  have hp1 : push (pairN O cur) (push s Fin.elim0) 1 = s := rfl
  rw [chooseE, oneE, Equations.proj, hp0, fE, fstPair, condNZ oneNeZero]
  by_cases hcx : cur = fieldM s 1
  · rw [eqIfSame _ _ _ _ _ (by rw [oneE, fieldE, Equations.proj, Equations.proj, hp0, hp1, gE, sndPair]; exact hcx),
      ite_eq_left hcx, chooseE, fieldE, Equations.proj, hp1]
    by_cases hd : fieldM s 0 = Z
    · rw [hd, condZ, ite_eq_left rfl]
      by_cases hf : at1 f (fieldM s 1) = S (fieldM s 2)
      · rw [eqIfSame _ _ _ _ _ (by rw [oneE, fieldE, incE, fieldE, Equations.proj, hp1]; exact hf),
          ite_eq_left hf, pairE, incE, Equations.zero, fieldE, Equations.proj, hp1]; rfl
      · rw [eqIfDiff _ _ _ _ _ (by rw [oneE, fieldE, incE, fieldE, Equations.proj, hp1]; exact hf),
          ite_eq_right hf, pairE, Equations.zero]
    · rw [condNZ hd, ite_eq_right hd]
      by_cases hf : at1 f (fieldM s 2) = S (fieldM s 1)
      · rw [eqIfSame _ _ _ _ _ (by rw [oneE, fieldE, incE, fieldE, Equations.proj, hp1]; exact hf),
          ite_eq_left hf, pairE, incE, Equations.zero, fieldE, Equations.proj, hp1]; rfl
      · rw [eqIfDiff _ _ _ _ _ (by rw [oneE, fieldE, incE, fieldE, Equations.proj, hp1]; exact hf),
          ite_eq_right hf, pairE, Equations.zero]
  · rw [eqIfDiff _ _ _ _ _ (by rw [oneE, fieldE, Equations.proj, Equations.proj, hp0, hp1, gE, sndPair]; exact hcx),
      ite_eq_right hcx, pairE, Equations.zero]

private theorem out_zig_bad (f : PR 1) (z : M) :
    StockLeftFold.out (zigStepPR f) z (pairN Z Z) = pairN Z Z := by
  let gPR : PR 2 := one Aperture.Code.second
    (two (Aperture.Code.iterate (advance (zigStepPR f)))
      (.proj 0) (pair (.proj 0) (.proj 1)))
  have ge : ∀ x : M, at2 gPR x (pairN Z Z) = StockLeftFold.out (zigStepPR f) x (pairN Z Z) := by
    intro x; unfold at2 gPR StockLeftFold.out scan
    rw [oneE, twoE, pairE, Equations.proj, Equations.proj, gE]; rfl
  have he : ∀ x : M, at2 (.proj 1) x (pairN Z Z) = pairN Z Z := fun x => by
    unfold at2; rw [Equations.proj]; rfl
  have res := list_induction_eq gPR (.proj 1) (pairN Z Z)
    (by rw [ge, he, out_zero])
    (fun y ys ih => by rw [ge, he] at ih ⊢; rw [out_cons, zigStep_bad, ih])
    z
  rwa [ge, he] at res

theorem zigOk_nil (f : PR 1) (a : M) : zigOk f Z a a := out_zero _ _

theorem zigOk_forth {f : PR 1} {z a y b : M} (h : at1 f a = S y) (hz : zigOk f z y b) :
    zigOk f (consN (zigForthM a y) z) a b := by
  rw [zigOk, zigEndM, out_cons, zigStep_ok, zigForthM, fieldM_node2_0, fieldM_node2_1, fieldM_node2_2,
    lit_zero, ite_eq_left rfl, ite_eq_left rfl, ite_eq_left h]
  exact hz

theorem zigOk_back {f : PR 1} {z a y b : M} (h : at1 f y = S a) (hz : zigOk f z y b) :
    zigOk f (consN (zigBackM a y) z) a b := by
  rw [zigOk, zigEndM, out_cons, zigStep_ok, zigBackM, fieldM_node2_0, fieldM_node2_1, fieldM_node2_2,
    lit_succ 0, lit_zero, ← O, ite_eq_left rfl, ite_eq_right oneNeZero, ite_eq_left h]
  exact hz

theorem zigOk_append {f : PR 1} {z1 z2 a b c : M}
    (h1 : zigOk f z1 a b) (h2 : zigOk f z2 b c) : zigOk f (app z1 z2) a c := by
  rw [zigOk, zigEndM, out_app, ← zigEndM, h1]; exact h2

/-- Flip one zig step `(dir, x, y) ↦ (1 - dir, y, x)` and reverse a zig. -/
def flipStepPR : PR 1 :=
  let s := PR.proj 0
  let dir := chooseZero (field s 0) (inc .zero) .zero
  pushPR dir (pushPR (field s 2) (pushPR (field s 1) .zero))

def revZigStepPR : PR 2 :=
  two appPR (.proj 1) (pushPR (one flipStepPR (.proj 0)) .zero)

def revZigPR : PR 1 :=
  two (foldrPR revZigStepPR) (.proj 0) .zero

def revZigM (z : M) : M := at1 revZigPR z

theorem flipStep_eval (s : M) :
    at1 flipStepPR s =
      consN (Aperture.PRA.cond (fieldM s 0) O Z) (consN (fieldM s 2) (consN (fieldM s 1) Z)) := by
  unfold at1 flipStepPR
  simp only [pushE, chooseE, fieldE, incE, Equations.proj, Equations.zero]
  rfl

theorem revZigM_Z : revZigM (Z : M) = Z := by
  unfold revZigM revZigPR at1
  rw [twoE, Equations.proj, Equations.zero]
  exact foldrM_Z revZigStepPR Z

theorem revZigM_cons (s z : M) :
    revZigM (consN s z) = app (revZigM z) (consN (at1 flipStepPR s) Z) := by
  have heq : ∀ w : M, revZigM w = foldrM revZigStepPR w Z := by
    intro w; unfold revZigM revZigPR at1; rw [twoE, Equations.proj, Equations.zero]; rfl
  rw [heq (consN s z), foldrM_cons, ← heq z]
  unfold at2 revZigStepPR
  rw [twoE, pushE, oneE, Equations.proj, Equations.proj, Equations.zero, app_exact]
  rfl

/-- PR valley builder folding right over a zig `z` starting from `(b, Z, Z)`. -/
def valleyStepPR : PR 2 :=
  let s := PR.proj 0
  let v := PR.proj 1
  let dir := field s 0
  let x := field s 1
  let y := field s 2
  let meet := one Aperture.Code.first v
  let lr := one Aperture.Code.second v
  let L := one Aperture.Code.first lr
  let R := one Aperture.Code.second lr
  chooseZero dir
    (pair meet (pair (pushPR y L) R))
    (chooseZero L
      (pair x (pair .zero (two appPR R (pushPR x .zero))))
      (pair meet (pair (tl L) R)))

def valleyPR : PR 2 :=
  two (foldrPR valleyStepPR) (.proj 0) (pair (.proj 1) (pair .zero .zero))

def valleyM (z b : M) : M := at2 valleyPR z b

theorem valleyM_Z (b : M) : valleyM Z b = pairN b (pairN Z Z) := by
  unfold valleyM valleyPR at2
  rw [twoE, pairE, pairE, Equations.proj, Equations.proj, Equations.zero]
  exact foldrM_Z valleyStepPR _

theorem valleyM_cons (s z b : M) :
    let v := valleyM z b
    let meet := F v
    let L := F (G v)
    let R := G (G v)
    valleyM (consN s z) b =
      if fieldM s 0 = Z then pairN meet (pairN (consN (fieldM s 2) L) R)
      else if L = Z then pairN (fieldM s 1) (pairN Z (app R (consN (fieldM s 1) Z)))
      else pairN meet (pairN (tail L) R) := by
  intro v meet L R
  have heq : ∀ w : M, valleyM w b = foldrM valleyStepPR w (pairN b (pairN Z Z)) := by
    intro w; unfold valleyM valleyPR at2
    rw [twoE, pairE, pairE, Equations.proj, Equations.proj, Equations.zero]; rfl
  rw [heq (consN s z), foldrM_cons, ← heq z]
  unfold at2 valleyStepPR
  have hp0 : push s (push (valleyM z b) Fin.elim0) 0 = s := rfl
  have hp1 : push s (push (valleyM z b) Fin.elim0) 1 = valleyM z b := rfl
  rw [chooseE, fieldE, Equations.proj, hp0]
  by_cases hd : fieldM s 0 = Z
  · rw [hd, condZ, ite_eq_left rfl, pairE, pairE, oneE, pushE, fieldE, oneE, oneE, oneE, oneE,
      Equations.proj, Equations.proj, hp0, hp1, fE, gE, fE, gE]
  · rw [condNZ hd, ite_eq_right hd, chooseE, oneE, oneE, Equations.proj, hp1, gE, fE]
    by_cases hL : F (G (valleyM z b)) = Z
    · rw [hL, condZ, ite_eq_left hL, pairE, pairE, fieldE, Equations.zero, twoE, oneE, oneE,
        pushE, fieldE, Equations.proj, Equations.proj, Equations.zero, hp0, hp1, gE, gE, app_exact]
    · rw [condNZ hL, ite_eq_right hL, pairE, pairE, oneE, tailE, oneE, oneE, oneE, oneE,
        Equations.proj, hp1, fE, gE, fE, gE]

/-- Exact PR valley witness for any valid `Zig` in every PRA model `M`. -/
theorem zig_valley {f : PR 1} {z a b : M} (hz : zigOk f z a b) :
    let v := valleyM z b
    pathOk f (F (G v)) a (F v) ∧ pathOk f (G (G v)) b (F v) := by
  let L := at1 lenPR z
  -- For j ≤ₚ L, let k = L ⊖ₚ j. Look at suffix suf(j) = run tailPR k z and state st(j) = scan (zigStepPR f) k z (pairN O a).
  have hgood : ∀ k : M, k ≤ₚ L → F (G (scan (zigStepPR f) k z (pairN O a))) = O := by
    intro k hk
    have hsplit : scan (zigStepPR f) L z (pairN O a) =
        run (advance (zigStepPR f)) (L ⊖ₚ k) (scan (zigStepPR f) k z (pairN O a)) := by
      unfold scan; rw [← runPlus, invSub k L hk]
    have hend : G (scan (zigStepPR f) L z (pairN O a)) = pairN O b := by
      rw [← out_eq_len]; exact hz
    by_cases hok : F (G (scan (zigStepPR f) k z (pairN O a))) = O
    · exact hok
    · -- Actually F (G (scan ...)) is always O or Z; if Z, it stays bad!
      have h01 : ∀ i : M, F (G (scan (zigStepPR f) i z (pairN O a))) = O ∨
          G (scan (zigStepPR f) i z (pairN O a)) = pairN Z Z := by
        refine Model.induction (fun i =>
          F (G (scan (zigStepPR f) i z (pairN O a))) = O ∨
          G (scan (zigStepPR f) i z (pairN O a)) = pairN Z Z)
          (by unfold scan run F G; pra_matrix) ?_ ?_
        · rw [scan, runZ, sndPair, fstPair]; exact .inl rfl
        · intro i ih
          rw [state_step]
          by_cases hf : F (scan (zigStepPR f) i z (pairN O a)) = Z
          · rw [hf, condZ]; exact ih
          · rw [condNZ hf, sndPair]
            rcases ih with ho | hbad
            · have hpair : G (scan (zigStepPR f) i z (pairN O a)) =
                  pairN O (G (G (scan (zigStepPR f) i z (pairN O a)))) := by
                conv => lhs; rw [← StockPairRaw.pair_eta (G (scan (zigStepPR f) i z (pairN O a)))]
                rw [ho]
              rw [hpair, zigStep_ok]
              split
              · split
                · split
                  · left; rw [fstPair]
                  · right; rfl
                · split
                  · left; rw [fstPair]
                  · right; rfl
              · right; rfl
            · rw [hbad, zigStep_bad]; exact .inr rfl
      rcases h01 k with ho | hbad
      · exact ho
      · exfalso
        have hstay : ∀ m : M, G (run (advance (zigStepPR f)) m (scan (zigStepPR f) k z (pairN O a))) = pairN Z Z := by
          refine Model.induction (fun m =>
            G (run (advance (zigStepPR f)) m (scan (zigStepPR f) k z (pairN O a))) = pairN Z Z)
            (by unfold scan run G; pra_matrix) ?_ ?_
          · rw [runZ]; exact hbad
          · intro m ihm
            rw [runS, step_eval]
            by_cases hf : F (run (advance (zigStepPR f)) m (scan (zigStepPR f) k z (pairN O a))) = Z
            · rw [hf, condZ]; exact ihm
            · rw [condNZ hf, sndPair, ihm, zigStep_bad]
        have hbadEnd := hstay (L ⊖ₚ k)
        rw [← hsplit, hend] at hbadEnd
        have := congrArg F hbadEnd
        rw [fstPair, fstPair] at this
        exact oneNeZero this
  have hwalk : ∀ j : M, j ≤ₚ L →
      let k := L ⊖ₚ j
      let suf := run tailPR k z
      let cur := G (G (scan (zigStepPR f) k z (pairN O a)))
      let v := valleyM suf b
      pathOk f (F (G v)) cur (F v) ∧ pathOk f (G (G v)) b (F v) := by
    refine Model.induction (fun j => j ≤ₚ L →
      let k := L ⊖ₚ j
      let suf := run tailPR k z
      let cur := G (G (scan (zigStepPR f) k z (pairN O a)))
      let v := valleyM suf b
      pathOk f (F (G v)) cur (F v) ∧ pathOk f (G (G v)) b (F v))
      (by unfold LEq pathOk pathEndM StockLeftFold.out scan run F G valleyM; pra_matrix)
      ?_ ?_
    · intro _
      dsimp only
      rw [subZ, run_tail_len, valleyM_Z, fstPair, sndPair, fstPair, sndPair]
      have hend : G (scan (zigStepPR f) L z (pairN O a)) = pairN O b := by
        rw [← out_eq_len]; exact hz
      rw [hend, sndPair]
      exact ⟨pathOk_nil f b, pathOk_nil f b⟩
    · intro j ih hSj
      have hj : j ≤ₚ L := leTrans (leStep j) hSj
      have hih := ih hj
      dsimp only at hih ⊢
      let k := L ⊖ₚ S j
      have hSk : L ⊖ₚ j = S k := sub_pred_of_lt hSj
      have hk_le : k ≤ₚ L := by
        have h1 := invSub (S j) L hSj
        rw [← h1]; exact leParts' (S j) k
      have hSk_le : S k ≤ₚ L := by
        rw [← hSk]; conv => rhs; rw [← invSub j L hj]
        exact leParts' j (L ⊖ₚ j)
      have hnz : run tailPR k z ≠ Z := run_tail_ne_zero hSk_le
      let s := Aperture.PRA.head (run tailPR k z)
      let rest := tail (run tailPR k z)
      have hrest : run tailPR (S k) z = rest := by rw [runS, StockWordFields.tail_model]
      have hsuf : run tailPR k z = consN s rest := (cons_eta _ hnz).symm
      rw [hSk, hrest] at hih
      -- Extract the single zig step from st(k) to st(S k)
      have hok_k := hgood k hk_le
      have hok_Sk := hgood (S k) hSk_le
      let curK := G (G (scan (zigStepPR f) k z (pairN O a)))
      let curSk := G (G (scan (zigStepPR f) (S k) z (pairN O a)))
      have hpairK : G (scan (zigStepPR f) k z (pairN O a)) = pairN O curK := by
        conv => lhs; rw [← StockPairRaw.pair_eta (G (scan (zigStepPR f) k z (pairN O a)))]
        rw [hok_k]
      have hstep_st : G (scan (zigStepPR f) (S k) z (pairN O a)) = at2 (zigStepPR f) (pairN O curK) s := by
        rw [state_step, scan_fst, condNZ hnz, sndPair, hpairK]
      rw [zigStep_ok] at hstep_st
      have hcx : curK = fieldM s 1 := by
        by_cases h : curK = fieldM s 1
        · exact h
        · rw [ite_eq_right h] at hstep_st
          rw [hstep_st, fstPair] at hok_Sk
          exact False.elim (zeroNeOne hok_Sk)
      rw [ite_eq_left hcx] at hstep_st
      -- Now split on dir = fieldM s 0
      rw [hsuf, valleyM_cons]
      by_cases hd : fieldM s 0 = Z
      · rw [ite_eq_left hd] at hstep_st ⊢
        have hf : at1 f (fieldM s 1) = S (fieldM s 2) := by
          by_cases h : at1 f (fieldM s 1) = S (fieldM s 2)
          · exact h
          · rw [ite_eq_right h] at hstep_st
            rw [hstep_st, fstPair] at hok_Sk
            exact False.elim (zeroNeOne hok_Sk)
        rw [ite_eq_left hf] at hstep_st
        have hcurSk : curSk = fieldM s 2 := by
          change G (G (scan (zigStepPR f) (S k) z (pairN O a))) = _
          rw [hstep_st, sndPair]
        rw [fstPair, sndPair, fstPair, sndPair]
        refine ⟨pathOk_cons (show at1 f curK = S (fieldM s 2) by rw [hcx]; exact hf) ?_, hih.2⟩
        rw [← hcurSk]; exact hih.1
      · rw [ite_eq_right hd] at hstep_st ⊢
        have hf : at1 f (fieldM s 2) = S (fieldM s 1) := by
          by_cases h : at1 f (fieldM s 2) = S (fieldM s 1)
          · exact h
          · rw [ite_eq_right h] at hstep_st
            rw [hstep_st, fstPair] at hok_Sk
            exact False.elim (zeroNeOne hok_Sk)
        rw [ite_eq_left hf] at hstep_st
        have hcurSk : curSk = fieldM s 2 := by
          change G (G (scan (zigStepPR f) (S k) z (pairN O a))) = _
          rw [hstep_st, sndPair]
        by_cases hL : F (G (valleyM rest b)) = Z
        · rw [ite_eq_left hL, fstPair, sndPair, fstPair, sndPair]
          have hL0 := hih.1
          rw [hL, pathOk, pathEndM_Z] at hL0
          have hmeet : curSk = F (valleyM rest b) := by
            have := congrArg G hL0; rw [sndPair, sndPair] at this; exact this
          refine ⟨show pathOk f Z curK (fieldM s 1) by rw [hcx]; exact pathOk_nil f _, ?_⟩
          exact pathOk_last hih.2 (by rw [← hmeet, hcurSk]; exact hf)
        · rw [ite_eq_right hL, fstPair, sndPair, fstPair, sndPair]
          have hL0 := hih.1
          rw [← cons_eta _ hL, pathOk, pathEndM_cons] at hL0
          have hw : at1 f curSk = S (Aperture.PRA.head (F (G (valleyM rest b)))) := by
            by_cases h : at1 f curSk = S (Aperture.PRA.head (F (G (valleyM rest b))))
            · exact h
            · rw [ite_eq_right h] at hL0
              have := congrArg F hL0; rw [fstPair, fstPair] at this
              exact False.elim (zeroNeOne this)
          rw [ite_eq_left hw] at hL0
          rw [hcurSk, hf] at hw
          have hhead : fieldM s 1 = Aperture.PRA.head (F (G (valleyM rest b))) := Equations.inj _ _ hw
          refine ⟨show pathOk f (tail (F (G (valleyM rest b)))) curK (F (valleyM rest b)) by
            rw [hcx, hhead]; exact hL0, hih.2⟩
  have hfin := hwalk L (leR L)
  dsimp only at hfin
  rw [subSelf, runZ, scan, runZ, sndPair, sndPair] at hfin
  exact hfin

theorem zig_toRigid {f : PR 1} {z a b : M} (hr : at1 f b = Z) (hz : zigOk f z a b) :
    pathOk f (F (G (valleyM z b))) a b := by
  have hv := zig_valley hz
  have hrb := pathOk_rigid hr hv.2
  have h1 := hv.1
  rw [← hrb.1] at h1
  exact h1

theorem zig_rigidEq {f : PR 1} {z a b : M}
    (hra : at1 f a = Z) (hrb : at1 f b = Z) (hz : zigOk f z a b) : a = b :=
  (pathOk_rigid hra (zig_toRigid hrb hz)).1

/-! ### Exact `rootBetaPR` and `nearAmbient_rigid` in arbitrary PRA models -/

def rootBetaPR : PR 1 :=
  let w := PR.proj 0
  let fn := field w 1
  let arg := field w 2
  matchTag w 9
    (matchTag fn 6
      (inc (two plugPR (pair (field fn 2) .zero) arg))
      .zero)
    .zero

def rootBetaM (w : M) : M := at1 rootBetaPR w

theorem rootBetaM_beta (s a t : M) :
    rootBetaM (eApM (eAbsM s a) t) = S (at2 plugPR (pairN a Z) t) := by
  unfold rootBetaM rootBetaPR at1
  rw [matchTagHit _ _ _ 9 _ (by rw [Equations.proj]; exact fieldM_node2_0 9 _ _)]
  rw [matchTagHit _ _ _ 6 _ (by rw [fieldE, Equations.proj]; change fieldM (fieldM (eApM (eAbsM s a) t) 1) 0 = lit 6; rw [eApM, fieldM_node2_1, eAbsM, fieldM_node2_0])]
  rw [incE, twoE, pairE, fieldE, fieldE, Equations.zero, fieldE, Equations.proj]
  change S (at2 plugPR (pairN (fieldM (fieldM (eApM (eAbsM s a) t) 1) 2) Z) (fieldM (eApM (eAbsM s a) t) 2)) = _
  rw [eApM, fieldM_node2_1, fieldM_node2_2, eAbsM, fieldM_node2_2]

theorem rootBetaM_of_ne_ap {w : M} (h : fieldM w 0 ≠ lit 9) : rootBetaM w = Z := by
  unfold rootBetaM rootBetaPR at1
  rw [matchTagMiss _ _ _ 9 _ (by rw [Equations.proj]; exact h), Equations.zero]

theorem rootBetaM_some_ap {w v : M} (h : rootBetaM w = S v) : fieldM w 0 = lit 9 := by
  by_cases h9 : fieldM w 0 = lit 9
  · exact h9
  · rw [rootBetaM_of_ne_ap h9] at h; exact False.elim (Equations.nz v h.symm)

theorem rootBetaM_bot : rootBetaM (eBotM : M) = Z :=
  rootBetaM_of_ne_ap (by rw [eBotM, fieldM_node0_0]; exact lit_ne (by decide))

theorem rootBetaM_eq (a b : M) : rootBetaM (eEqM a b) = Z :=
  rootBetaM_of_ne_ap (by rw [eEqM, fieldM_node2_0]; exact lit_ne (by decide))

theorem rootBetaM_neg (a : M) : rootBetaM (eNegM a) = Z :=
  rootBetaM_of_ne_ap (by rw [eNegM, fieldM_node1_0]; exact lit_ne (by decide))

theorem rootBetaM_conj (a b : M) : rootBetaM (eConjM a b) = Z :=
  rootBetaM_of_ne_ap (by rw [eConjM, fieldM_node2_0]; exact lit_ne (by decide))

theorem rootBetaM_all (s a : M) : rootBetaM (eAllM s a) = Z :=
  rootBetaM_of_ne_ap (by rw [eAllM, fieldM_node2_0]; exact lit_ne (by decide))

/-- Arbitrary-PRA-model counterpart of `StockSponsorPlay.nearAmbient`'s rigidity lemma:
a rigid positive core formula connected by a `rootBeta` zig to an ambient negative
formula in a bad roof must be syntactically equal to that negative formula. -/
theorem nearAmbient_rigid {C z a b : M} (hC : badRoofM C = O) (hm : memM (sNegM b) C = O)
    (hra : rootBetaM a = Z) (hz : zigOk rootBetaPR z a b) : a = b := by
  have hv := zig_valley hz
  have hma := pathOk_rigid hra hv.1
  have hR := hv.2
  rw [← hma.1] at hR
  by_cases hRz : G (G (valleyM z b)) = Z
  · rw [hRz, pathOk, pathEndM_Z] at hR
    have := congrArg G hR
    rw [sndPair, sndPair] at this
    exact this.symm
  · exfalso
    rw [← cons_eta _ hRz, pathOk, pathEndM_cons] at hR
    have hbStep : rootBetaM b = S (Aperture.PRA.head (G (G (valleyM z b)))) := by
      change (if rootBetaM b = S (Aperture.PRA.head (G (G (valleyM z b)))) then _ else _) = _ at hR
      by_cases h : rootBetaM b = S (Aperture.PRA.head (G (G (valleyM z b))))
      · exact h
      · rw [ite_eq_right h] at hR
        have := congrArg F hR; rw [fstPair, fstPair] at this
        exact False.elim (zeroNeOne this)
    have h9 := rootBetaM_some_ap hbStep
    have hbadZ : rawBadM b = Z :=
      rawBadM_other (by rw [h9]; exact lit_ne (by decide))
        (by rw [h9]; exact lit_ne (by decide))
        (by rw [h9]; exact lit_ne (by decide))
        (by rw [h9]; exact lit_ne (by decide))
        (by rw [h9]; exact lit_ne (by decide))
        (by rw [h9]; exact lit_ne (by decide))
    exact badNegativeM hC hm hbadZ

#print axioms out_app
#print axioms pathOk_rigid
#print axioms pathOk_last
#print axioms zig_valley
#print axioms zig_toRigid
#print axioms zig_rigidEq
#print axioms rootBetaM_beta
#print axioms nearAmbient_rigid

end StockSponsor.PRA
