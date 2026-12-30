import StockSponsorPRAStaticMachine
import StockSponsorPRACells
import StockSponsorRootImage
import StockOriginalLaunchIngress
import StockModelSourceAdmission

/-!
**Search terms** · arbitrary PRA model | eval_lit | initial root image |
storeAt equals seatsM | Scope.keys emptyCtx | init_bad | init_canon | init_price |
genuine planPR closedPR bridge

Proves in every PRA model `[Ops M] [Model M]`:
1. `eval_lit`: evaluating any `f : PR k` on standard literals `lit ∘ xs` equals `lit (f.eval xs)`.
2. `Scope_keys_empty`: `Scope.keys (emptyCtx n) = Z` for every (possibly nonstandard) width `n : M`.
3. `target_root`: when `at1 provesPR p = O`, `Occurrence.target` on `addrM p` evaluates to the
   exact singleton contradiction roof `rootRoofM := consN (sNegM eq01M) Z`.
4. `sinkM_eq01M_lit` and `seatsM_rootRoofM_lit`: symbolic equality of `seatsM rootRoofM` and
   `Number.store (seats [neg eq01E])`.
5. `init_bad_root`, `init_canon_root`, and **`init_price_planPR`**:
   for every `p : M` with `at1 provesPR p = O`,
   `at2 fillPR (at1 planPR (addrM p)) (seatsM rootRoofM) = at1 closedPR p`.

This discharges three of the seven laws of `CodeBackend.Laws M` (`init_bad`, `init_canon`,
`init_price`) directly for the genuine `StockSponsor.Static.planPR` compiler.
-/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.PRA
open Aperture.Bridge (PR test)
open Aperture.Code (one two inc pred chooseZero add sub eqIf ltIf pair first second hd tl
  left right constant consCode iterate)
open Aperture.PRA
open Aperture.PRA.StockPairRaw (cons_eta head_zero tail_zero)
open Aperture.PRA.StockWordFields (push_model const_model tail_model head_model field_model)
open Aperture.PRA.StockRawAppend (app app_zero app_cons)
open Aperture.PRA.StockOriginalLaunchIngress (width emptyCtx root actual_root empty_zero empty_succ
  exact_width exact_closed)
open Aperture.PRA.StockModelSourceAdmission (accepted_inference)
open StockIndexedUnifiedPRScaffold (lookupPR tailPR headPR nodeCode vec)
open StockIndexedUnifiedPRRawRoles (lenPR)
open StockIndexedUnifiedPRRawPaintRows (mapVec)
open StockSponsor.Graph.Numeric (scan rev cat)
open StockSponsor.Number (fillPR loadPR rootImagePR closedPR)
open StockSponsorOriginalRawProof (provesPR goalPR codeGoal goal_run)
open StockSponsor.Static (code addressPR atImage planPR Occurrence binary Rep foldStep down Scope)
open StockIndexedUnifiedBadTotal (contradiction)
open RichGentzen RichGentzen.Signed

attribute [local instance] Classical.propDecidable

variable {M : Type} [Ops M] [Model M]

/-! ### Standard-literal evaluation theorem `eval_lit` in every PRA model `M` -/

theorem eval_lit {k : Nat} (f : PR k) (xs : Fin k → Nat) :
    eval f (fun i => (lit (xs i) : M)) = lit (f.eval xs) := by
  induction f with
  | zero => exact (Equations.zero _).trans lit_zero.symm
  | succ =>
    have h : (fun i : Fin 1 => (lit (xs i) : M)) = Aperture.PRA.push (lit (xs 0) : M) Fin.elim0 := by
      funext i; refine Fin.cases rfl (fun j => Fin.elim0 j) i
    rw [h]
    change S (lit (xs 0) : M) = lit (xs 0 + 1)
    exact (lit_succ (M := M) (xs 0)).symm
  | proj i => rw [Equations.proj]; rfl
  | comp g gs ihg ihgs =>
    rw [Equations.comp, PR.eval]
    have hfun : (fun j => eval (gs j) (fun i => (lit (xs i) : M))) =
        (fun j => (lit ((gs j).eval xs) : M)) := funext (fun j => ihgs j xs)
    rw [hfun]
    exact ihg _
  | @recN n g h ihg ihh =>
    have hcons : ∀ (a : Nat) (tl : Fin n → Nat),
        (fun i : Fin (n + 1) => (lit (Aperture.Bridge.cons a tl i) : M)) =
          Aperture.PRA.push (lit a : M) (fun j => lit (tl j)) := by
      intro a tl; funext i
      refine Fin.cases rfl (fun j => rfl) i
    have hcons2 : ∀ (b a : Nat) (tl : Fin n → Nat),
        (fun i : Fin (n + 2) => (lit (Aperture.Bridge.cons b (Aperture.Bridge.cons a tl) i) : M)) =
          Aperture.PRA.push (lit b : M) (Aperture.PRA.push (lit a : M) (fun j => lit (tl j))) := by
      intro b a tl; funext i
      refine Fin.cases rfl (fun j => Fin.cases rfl (fun l => rfl) j) i
    have hexp : xs = Aperture.Bridge.cons (xs 0) (fun j => xs j.succ) := by
      funext i; refine Fin.cases rfl (fun j => rfl) i
    rw [hexp]
    generalize xs 0 = a
    generalize (fun j : Fin n => xs j.succ) = tl
    induction a with
    | zero =>
      rw [hcons 0 tl, lit_zero, Equations.recZ]
      exact ihg tl
    | succ a iha =>
      rw [hcons (a + 1) tl, lit_succ, Equations.recS]
      change eval h (Aperture.PRA.push (eval (PR.recN g h) (Aperture.PRA.push (lit a) (fun j => lit (tl j))))
        (Aperture.PRA.push (lit a) (fun j => lit (tl j)))) = _
      rw [← hcons a tl, iha, hcons a tl,
        ← hcons2 (Aperture.Bridge.PR.eval (PR.recN g h) (Aperture.Bridge.cons a tl)) a tl]
      exact ihh _

theorem at1_lit (f : PR 1) (n : Nat) : at1 f (lit n : M) = lit (Aperture.Code.unary f n) := by
  unfold at1 Aperture.Code.unary
  have h : Aperture.PRA.push (lit n : M) Fin.elim0 =
      (fun i : Fin 1 => (lit (Aperture.Bridge.cons n Fin.elim0 i) : M)) := by
    funext i; refine Fin.cases rfl (fun j => Fin.elim0 j) i
  rw [h]; exact eval_lit f _

theorem at2_lit (f : PR 2) (a b : Nat) : at2 f (lit a : M) (lit b : M) = lit (test f a b) := by
  unfold at2 test
  have h : Aperture.PRA.push (lit a : M) (Aperture.PRA.push (lit b : M) Fin.elim0) =
      (fun i : Fin 2 => (lit (Aperture.Bridge.cons a (Aperture.Bridge.cons b Fin.elim0) i) : M)) := by
    funext i; refine Fin.cases rfl (fun j => Fin.cases rfl (fun l => Fin.elim0 l) j) i
  rw [h]; exact eval_lit f _

theorem lit_add (m n : Nat) : (lit (m + n) : M) = lit m ⊕ₚ lit n := by
  induction n with
  | zero => rw [Nat.add_zero, lit_zero, addZ]
  | succ n ih => rw [Nat.add_succ, lit_succ, ih, lit_succ, addS]

theorem lit_tri (n : Nat) : (lit (Aperture.Batch.tri n) : M) = tri (lit n) := by
  induction n with
  | zero => rw [Aperture.Batch.tri, lit_zero, triZ]
  | succ n ih => rw [Aperture.Batch.tri, lit_succ, lit_add, ih, lit_succ, triS]

theorem pairN_lit (a b : Nat) : pairN (lit a : M) (lit b : M) = lit (Aperture.Batch.encode a b) := by
  have h : (lit (Aperture.Batch.encode a b) : M) = pairN (lit a) (lit b) := by
    rw [Aperture.Batch.encode, lit_add, lit_tri, lit_add]; rfl
  exact h.symm

theorem consN_lit (a b : Nat) :
    consN (lit a : M) (lit b : M) = lit (Aperture.Batch.encode a b + 1) := by
  rw [consN, pairN_lit, lit_succ]

private theorem vec_nil : vec [] = 0 := rfl
private theorem vec_cons (a : Nat) (as : List Nat) :
    vec (a :: as) = Aperture.Batch.encode a (vec as) + 1 := rfl

theorem node0_lit (t : Nat) : (node0M t : M) = lit (nodeCode t []) := by
  unfold node0M nodeCode; rw [vec_nil, ← lit_zero, consN_lit]

theorem node1_lit (t a : Nat) : (node1M t (lit a) : M) = lit (nodeCode t [a]) := by
  unfold node1M nodeCode; rw [vec_cons, vec_nil, ← lit_zero, consN_lit, consN_lit]

theorem node2_lit (t a b : Nat) : (node2M t (lit a) (lit b) : M) = lit (nodeCode t [a, b]) := by
  unfold node2M nodeCode; rw [vec_cons, vec_cons, vec_nil, ← lit_zero, consN_lit, consN_lit, consN_lit]

theorem node3_lit (t a b c : Nat) :
    (node3M t (lit a) (lit b) (lit c) : M) = lit (nodeCode t [a, b, c]) := by
  unfold node3M nodeCode
  rw [vec_cons, vec_cons, vec_cons, vec_nil, ← lit_zero, consN_lit, consN_lit, consN_lit, consN_lit]

theorem tabulate_eval {X A B : Type} [StockSponsor.Static.Pack A] [StockSponsor.Static.Pack B]
    {u : X → Nat} {l : X → List A} (f : X → A → B)
    (p : Rep u l)
    (g : Rep (fun z : A × X => Aperture.Batch.encode (code z.1) (u z.2)) (fun z => f z.2 z.1))
    (x : M) :
    at1 (Rep.tabulate f p g).out.pr x = at2 (mapVec (binary g.out.pr)) (at1 p.out.pr x) x := by
  unfold at1 Rep.tabulate StockSponsor.Static.Calc.combine StockSponsor.Static.input
  have hp0 : push x Fin.elim0 0 = x := rfl
  rw [twoE, Equations.proj, hp0]

/-! ### Empty-context header vanishing for arbitrary (possibly nonstandard) width `n : M` -/

theorem tail_emptyCtx (n i : M) : run tailPR i (emptyCtx n) = emptyCtx (n ⊖ₚ i) := by
  refine Model.induction (fun k => run tailPR k (emptyCtx n) = emptyCtx (n ⊖ₚ k))
    (by unfold run emptyCtx; pra_matrix) ?_ ?_ i
  · rw [runZ, subZ]
  · intro k ih
    rw [runS, ih, tail_model]
    by_cases h : n ⊖ₚ k = Z
    · rw [h, empty_zero, tail_zero, subS, h, predZ, empty_zero]
    · rw [← pos h, empty_succ, tailCons, subS, ← pos h, predS]

theorem lookup_emptyCtx (n i : M) :
    at2 lookupPR i (emptyCtx n) = Z ∨ at2 lookupPR i (emptyCtx n) = O := by
  unfold at2 lookupPR
  rw [oneE, twoE, Equations.proj, Equations.proj]
  change at1 headPR (run tailPR i (emptyCtx n)) = Z ∨ at1 headPR (run tailPR i (emptyCtx n)) = O
  rw [tail_emptyCtx]
  by_cases h : n ⊖ₚ i = Z
  · left; rw [h, empty_zero]; unfold at1 headPR
    have hp0 : Aperture.PRA.push (Z : M) Fin.elim0 0 = Z := rfl
    rw [chooseE, Equations.proj, hp0, condZ, Equations.zero]
  · right; rw [← pos h, empty_succ]; unfold at1 headPR
    have hp0 : Aperture.PRA.push (consN Z (emptyCtx (Aperture.PRA.P (n ⊖ₚ i)))) Fin.elim0 0 =
        consN Z (emptyCtx (Aperture.PRA.P (n ⊖ₚ i))) := rfl
    rw [chooseE, Equations.proj, hp0]
    change cond (S (pairN Z (emptyCtx (Aperture.PRA.P (n ⊖ₚ i))))) _ _ = O
    rw [condS, incE, oneE, onePredE, Equations.proj, hp0, fE]
    change S (F (Aperture.PRA.P (S (pairN Z (emptyCtx (Aperture.PRA.P (n ⊖ₚ i))))))) = O
    rw [predS, fstPair]; rfl

theorem mapVec_zeros {f : PR 2} {cfg : M} (hf : ∀ a : M, at2 f a cfg = Z) (w : M) :
    at2 (mapVec f) w cfg = emptyCtx (at1 lenPR w) := by
  let q : PR 2 := eqIf (two (mapVec f) (.proj 0) (.proj 1))
    (two StockIndexedUnifiedPRRawRoles.repeatPR (one lenPR (.proj 0)) .zero) .zero (inc .zero)
  have hq : ∀ x : M, at2 q x cfg = Z ↔ at2 (mapVec f) x cfg = emptyCtx (at1 lenPR x) := by
    intro x; unfold at2 q emptyCtx
    have hp0 : push x (push cfg Fin.elim0) 0 = x := rfl
    have hp1 : push x (push cfg Fin.elim0) 1 = cfg := rfl
    by_cases h : at2 (mapVec f) x cfg = at2 StockIndexedUnifiedPRRawRoles.repeatPR (at1 lenPR x) Z
    · rw [eqIfSame _ _ _ _ _ (by rw [twoE, twoE, oneE, Equations.proj, Equations.proj, Equations.zero, hp0, hp1]; exact h),
        Equations.zero]
      exact ⟨fun _ => h, fun _ => rfl⟩
    · rw [eqIfDiff _ _ _ _ _ (by rw [twoE, twoE, oneE, Equations.proj, Equations.proj, Equations.zero, hp0, hp1]; exact h),
        incE, Equations.zero]
      exact ⟨fun e => False.elim (Equations.nz Z e), fun e => False.elim (h e)⟩
  refine (hq w).mp (strong_induction q cfg (fun x ih => ?_) w)
  rw [hq]
  by_cases hz : x = Z
  · rw [hz, mapVec_Z, lenPR_Z, empty_zero]
  · have htl : Aperture.PRA.tail x <ₚ x := by
      conv => rhs; rw [← cons_eta x hz]
      exact consGrows _ _
    have hih := (hq _).mp (ih _ htl)
    conv => lhs; rw [← cons_eta x hz, mapVec_cons, hf, hih]
    conv => rhs; rw [← cons_eta x hz, lenPR_cons, empty_succ]

theorem le_emptyCtx (n : M) : n ≤ₚ emptyCtx n := by
  refine Model.induction (fun k => k ≤ₚ emptyCtx k) (by unfold LEq emptyCtx; pra_matrix) ?_ ?_ n
  · rw [empty_zero]; exact leR Z
  · intro k ih; rw [empty_succ]; exact leTrans (leSucc ih) (consGrows Z (emptyCtx k))

theorem revM_emptyCtx (n m : M) : revM (emptyCtx n) (emptyCtx m) = emptyCtx (n ⊕ₚ m) := by
  have hinv : ∀ t : M, t ≤ₚ n →
      run scan t (pairN (emptyCtx n) (emptyCtx m)) = pairN (emptyCtx (n ⊖ₚ t)) (emptyCtx (t ⊕ₚ m)) := by
    refine Model.induction (fun t => t ≤ₚ n →
        run scan t (pairN (emptyCtx n) (emptyCtx m)) = pairN (emptyCtx (n ⊖ₚ t)) (emptyCtx (t ⊕ₚ m)))
      (by unfold LEq run emptyCtx; pra_matrix) ?_ ?_
    · intro _; rw [runZ, subZ, addZero]
    · intro t ih hSt
      have ht : t ≤ₚ n := leTrans (leStep t) hSt
      have hne : n ⊖ₚ t ≠ Z := fun hz => lt_not_le hSt hz
      have hpred : n ⊖ₚ t = S (n ⊖ₚ S t) := by rw [subS]; exact (pos hne).symm
      rw [runS, ih ht, hpred, empty_succ, scan_cons, ← empty_succ, addSucc]
  have hat := hinv n (leR n)
  rw [subSelf, empty_zero] at hat
  conv => lhs; rw [revM_eval]; arg 1; arg 2; rw [← invSub n (emptyCtx n) (le_emptyCtx n)]
  rw [run_add, hat, run_idle scan (scan_Z _), sndPair]

theorem foldLeft_cat_emptyCtx (n : M) :
    run (foldStep (two cat (left (.proj 0)) (right (.proj 0)))) n (pairN (emptyCtx n) Z) = pairN Z Z := by
  refine Model.induction (fun k =>
      run (foldStep (two cat (left (.proj 0)) (right (.proj 0)))) k (pairN (emptyCtx k) Z) = pairN Z Z)
    (by unfold run emptyCtx; pra_matrix) ?_ ?_ n
  · rw [empty_zero, runZ]
  · intro k ih
    rw [empty_succ, run_step_front, foldStep_cons]
    have hcat : at1 (two cat (left (.proj 0)) (right (.proj 0))) (pairN (Z : M) Z) = Z := by
      unfold at1
      have hp0 : push (pairN (Z : M) Z) Fin.elim0 0 = pairN Z Z := rfl
      rw [twoE, leftE, rightE, Equations.proj, hp0, fstPair, sndPair]
      exact catM_Z Z
    rw [hcat]; exact ih

theorem down_Z : at1 down (Z : M) = Z := by
  unfold at1 down; rw [Equations.recZ, Equations.zero]

theorem flat_emptyCtx {X A : Type} [StockSponsor.Static.Pack A] {u : X → Nat} {l : X → List (List A)}
    (p : Rep u l) {x n : M} (hp : at1 p.out.pr x = emptyCtx n) :
    at1 p.flat.out.pr x = Z := by
  let fcat : PR 1 := two cat (left (.proj 0)) (right (.proj 0))
  have hev : at1 p.flat.out.pr x =
      G (run (foldStep fcat) (at1 lenPR (revM (at1 p.out.pr x) Z)) (pairN (revM (at1 p.out.pr x) Z) Z)) := by
    change eval (right (two (iterate (foldStep fcat))
      (one lenPR (two rev p.out.pr (constant 0)))
      (pair (two rev p.out.pr (constant 0)) (constant 0)))) (push x Fin.elim0) = _
    rw [rightE, twoE, iterate_eq_run, oneE, twoE, pairE, twoE, constant_eval, lit_zero]
    rfl
  have hrev : revM (emptyCtx n) (Z : M) = emptyCtx n := by
    conv => lhs; arg 2; rw [← empty_zero (M := M)]
    rw [revM_emptyCtx, addZ]
  rw [hev, hp, hrev, exact_width, foldLeft_cat_emptyCtx, sndPair]

theorem Scope_keys_empty {X : Type} {u : X → Nat} {c : X → Z3Source.Ctx}
    (z : Rep u c) {x n : M} (hz : at1 z.out.pr x = emptyCtx n) :
    at1 z.Scope_keys.out.pr x = Z := by
  -- Scope_keys = flatMap _ z.length.List_range inner = (tabulate _ z.length.List_range inner).flat
  let s := (Rep.item (A := Nat) u).SortTy_ofLevel
  let d := (z.param Nat).Ctx_depth s
  let inner := Rep.tabulate (fun (y : Nat × X) (j : Nat) => (Z3Source.SortTy.ofLevel y.1, j))
    d.List_range ((s.param Nat).pair (Rep.item (A := Nat)
      (fun y : Nat × X => Aperture.Batch.encode (code y.1) (u y.2))))
  have hinner : ∀ i : M, at2 (binary inner.out.pr) i x = Z := by
    intro i
    have hdep : at1 d.out.pr (pairN i x) = Z := by
      change eval (chooseZero (two lookupPR (left (.proj 0)) (one z.out.pr (right (.proj 0))))
        (constant 0) (one pred (two lookupPR (left (.proj 0)) (one z.out.pr (right (.proj 0))))))
        (push (pairN i x) Fin.elim0) = Z
      have hp0 : push (pairN i x) Fin.elim0 0 = pairN i x := rfl
      have hzx : eval (one z.out.pr (right (.proj 0))) (push (pairN i x) Fin.elim0) = emptyCtx n := by
        rw [oneE, rightE, Equations.proj, hp0, sndPair]; exact hz
      rw [chooseE, twoE, leftE, Equations.proj, hp0, fstPair, hzx]
      rcases lookup_emptyCtx n i with h0 | h1
      · rw [h0, condZ, constant_eval, lit_zero]
      · rw [h1, condO, onePredE, twoE, leftE, Equations.proj, hp0, fstPair, hzx, h1, O, predS]
    have hr0 : at1 d.List_range.out.pr (pairN i x) = Z := by
      change eval (two rev (one down d.out.pr) (constant 0)) (push (pairN i x) Fin.elim0) = Z
      rw [twoE, oneE, constant_eval, lit_zero]
      change revM (at1 down (at1 d.out.pr (pairN i x))) Z = Z
      rw [hdep, down_Z, revM_Z]
    have hp0 : push i (push x Fin.elim0) 0 = i := rfl
    have hp1 : push i (push x Fin.elim0) 1 = x := rfl
    change eval (one inner.out.pr (pair (.proj 0) (.proj 1))) (push i (push x Fin.elim0)) = Z
    rw [oneE, pairE, Equations.proj, Equations.proj, hp0, hp1]
    change at1 inner.out.pr (pairN i x) = Z
    rw [tabulate_eval, hr0, mapVec_Z]
  let tab := Rep.tabulate
    (fun x i => List.map (fun j => (Z3Source.SortTy.ofLevel i, j))
      (List.range ((c x).depth (Z3Source.SortTy.ofLevel i))))
    z.length.List_range inner
  have htab : at1 tab.out.pr x =
      emptyCtx (at1 lenPR (at1 z.length.List_range.out.pr x)) := by
    rw [tabulate_eval]
    exact mapVec_zeros hinner _
  exact flat_emptyCtx tab htab

/-! ### Exact initial contradiction roof `rootRoofM`, `init_bad`, `init_canon`, and `seatsM` -/

/-- Exact coded formula `E.equality .nat .zero (.succ .zero)` in every PRA model `M`. -/
def eq01E : RichGentzen.E := RichGentzen.E.equality .nat .zero (.succ .zero)
def eq01M : M := lit (StockIndexedUnifiedPRPaint.termWord eq01E)
def rootRoofM : M := consN (sNegM (eq01M (M := M))) Z

private theorem termWord_zero : StockIndexedUnifiedPRPaint.termWord .zero = nodeCode 2 [] := rfl
private theorem termWord_succ (a : RichGentzen.E) :
    StockIndexedUnifiedPRPaint.termWord (.succ a) = nodeCode 3 [StockIndexedUnifiedPRPaint.termWord a] := rfl
private theorem termWord_eq (a b : RichGentzen.E) :
    StockIndexedUnifiedPRPaint.termWord (.eq a b) =
      nodeCode 8 [StockIndexedUnifiedPRPaint.termWord a, StockIndexedUnifiedPRPaint.termWord b] := rfl
private theorem termWord_conj (a b : RichGentzen.E) :
    StockIndexedUnifiedPRPaint.termWord (.conj a b) =
      nodeCode 11 [StockIndexedUnifiedPRPaint.termWord a, StockIndexedUnifiedPRPaint.termWord b] := rfl
private theorem termWord_all (s : Nat) (a : RichGentzen.E) :
    StockIndexedUnifiedPRPaint.termWord (.all s a) =
      nodeCode 12 [s, StockIndexedUnifiedPRPaint.termWord a] := rfl

private theorem field0_number (t : RichGentzen.E) :
    fieldM (lit (StockIndexedUnifiedPRPaint.termWord (RichGentzen.E.number t)) : M) 0 = lit 12 := by
  unfold RichGentzen.E.number
  rw [termWord_all, ← node2_lit 12, fieldM_node2_0]

theorem eq01M_shape :
    (eq01M : M) = eConjM (lit (StockIndexedUnifiedPRPaint.termWord (RichGentzen.E.number .zero)))
      (eConjM (lit (StockIndexedUnifiedPRPaint.termWord (RichGentzen.E.number (.succ .zero))))
        (eEqM eZeroM (eSuccM eZeroM))) := by
  unfold eq01M eq01E RichGentzen.E.equality eConjM eEqM eSuccM eZeroM
  rw [termWord_conj, termWord_conj, termWord_eq, termWord_succ, termWord_zero,
    node0_lit 2, node1_lit 3, node2_lit 8, node2_lit 11, node2_lit 11]

theorem bad_eq01M : rawBadM (eq01M : M) ≠ Z := by
  rw [eq01M_shape, rawBadM_conj, rawBadM_conj, rawBadM_eq, valM_zero, valM_succ, valM_zero,
    ite_eq_right (fun h => Equations.nz Z h.symm)]
  intro h
  have h1 : Aperture.PRA.cond (rawBadM (lit (StockIndexedUnifiedPRPaint.termWord (RichGentzen.E.number .zero)) : M))
      (Aperture.PRA.cond (rawBadM (lit (StockIndexedUnifiedPRPaint.termWord (RichGentzen.E.number (.succ .zero))) : M)) (O : M) O) O = Z := h
  by_cases b1 : rawBadM (lit (StockIndexedUnifiedPRPaint.termWord (RichGentzen.E.number .zero)) : M) = Z
  · rw [b1, condZ] at h1
    by_cases b2 : rawBadM (lit (StockIndexedUnifiedPRPaint.termWord (RichGentzen.E.number (.succ .zero))) : M) = Z
    · rw [b2, condZ] at h1; exact oneNeZero h1
    · rw [condNZ b2] at h1; exact oneNeZero h1
  · rw [condNZ b1] at h1; exact oneNeZero h1

theorem init_bad_root : badRoofM (rootRoofM : M) = O :=
  badConsM badRoofM_Z bad_eq01M

theorem init_canon_root (m : M) (hm : memM m (rootRoofM : M) = O) :
    m = sNegM (fieldM m 1) := by
  rw [rootRoofM, memM_cons] at hm
  by_cases h : sNegM eq01M = m
  · rw [← h, sNegM, fieldM_node1_1]; rfl
  · rw [ite_eq_right h, memM_Z] at hm; exact False.elim (zeroNeOne hm)

private theorem plan_stop : StockSponsor.Number.plan .stop = nodeCode 6 [] := rfl
private theorem plan_split (p : StockSponsor.Plan) :
    StockSponsor.Number.plan (.split p) = nodeCode 12 [StockSponsor.Number.plan p] := rfl
private theorem plan_both (r : Bool) (p q : StockSponsor.Plan) :
    StockSponsor.Number.plan (.both r p q) =
      nodeCode 8 [r.toNat, StockSponsor.Number.plan p, StockSponsor.Number.plan q] := rfl
private theorem plan_use (f x : StockSponsor.Arg) :
    StockSponsor.Number.plan (.use f x) =
      nodeCode 9 [StockSponsor.Number.arg f, StockSponsor.Number.arg x] := rfl
private theorem arg_slot (i : Nat) : StockSponsor.Number.arg (.slot i) = nodeCode 0 [i] := rfl
private theorem value_fn (p : StockSponsor.Plan) (vs : List StockSponsor.V) :
    StockSponsor.Number.value (.fn p vs) =
      nodeCode 2 [StockSponsor.Number.plan p, vec (vs.map StockSponsor.Number.value)] := by
  rw [StockSponsor.Number.value, StockSponsor.Number.store_vec]

private theorem value_unit : StockSponsor.Number.value .unit = 0 := rfl
private theorem stop_def : StockSponsor.stop = .fn .stop [.unit] := rfl

theorem stopVM_lit : (stopVM : M) = lit (StockSponsor.Number.value StockSponsor.stop) := by
  unfold stopVM valFnM planStopM valUnitM
  rw [stop_def, value_fn, plan_stop, List.map_cons, List.map_nil, value_unit, vec_cons, vec_nil,
    node0_lit 6, ← lit_zero, consN_lit, node2_lit 2]

theorem inspectPairM_true_lit :
    (inspectPairM O : M) = lit (StockSponsor.Number.plan (StockSponsor.inspectPair (.eq .zero (.succ .zero)))) := by
  have hbad : StockArithmeticTerminal.bad (.eq .zero (.succ .zero)) = true := rfl
  unfold StockSponsor.inspectPair
  rw [hbad, plan_split, plan_both, plan_use, plan_use, arg_slot, arg_slot, arg_slot, arg_slot,
    Bool.toNat_true]
  change node1M 12 (node3M 8 (lit 1) (node2M 9 (node1M 0 (lit 0)) (node1M 0 (lit 2)))
    (node2M 9 (node1M 0 (lit 1)) (node1M 0 (lit 3)))) = _
  rw [node1_lit 0 0, node1_lit 0 2, node2_lit 9, node1_lit 0 1, node1_lit 0 3, node2_lit 9,
    node3_lit 8, node1_lit 12]

private theorem sink_all (s : Nat) (a : RichGentzen.E) :
    StockSponsor.sink (.all s a) = StockSponsor.stop := rfl

private theorem sink_eq (a b : RichGentzen.E) :
    StockSponsor.sink (.eq a b) = StockSponsor.stop := rfl

private theorem sink_conj (a b : RichGentzen.E) :
    StockSponsor.sink (.conj a b) =
      .fn (StockSponsor.inspectPair b) [StockSponsor.sink a, StockSponsor.sink b] := rfl

theorem sinkM_eq01M_lit :
    sinkM (eq01M : M) = lit (StockSponsor.Number.value (StockSponsor.desk (.neg eq01E))) := by
  rw [eq01M_shape, sinkM_conj, sinkM_conj]
  have htag_n0 : fieldM (lit (StockIndexedUnifiedPRPaint.termWord (RichGentzen.E.number .zero)) : M) 0 = lit 12 :=
    field0_number .zero
  have htag_n1 : fieldM (lit (StockIndexedUnifiedPRPaint.termWord (RichGentzen.E.number (.succ .zero))) : M) 0 = lit 12 :=
    field0_number (.succ .zero)
  have htag_eq : fieldM (eEqM (eZeroM : M) (eSuccM eZeroM)) 0 = lit 8 := fieldM_node2_0 8 _ _
  rw [sinkM_other (by rw [htag_n0]; exact lit_ne (by decide)),
    sinkM_other (by rw [htag_n1]; exact lit_ne (by decide)),
    sinkM_other (by rw [htag_eq]; exact lit_ne (by decide))]
  have hb_eq : rawBadM (eEqM (eZeroM : M) (eSuccM eZeroM)) = O := by
    rw [rawBadM_eq, valM_zero, valM_succ, valM_zero, ite_eq_right (fun h => Equations.nz Z h.symm)]
  have hb_r : rawBadM (eConjM (lit (StockIndexedUnifiedPRPaint.termWord (RichGentzen.E.number (.succ .zero))))
      (eEqM (eZeroM : M) (eSuccM eZeroM))) = O := by
    rw [rawBadM_conj, hb_eq]
    by_cases b2 : rawBadM (lit (StockIndexedUnifiedPRPaint.termWord (RichGentzen.E.number (.succ .zero))) : M) = Z
    · rw [b2, condZ]
    · rw [condNZ b2]
  rw [hb_eq, hb_r]
  have hbad1 : StockArithmeticTerminal.bad (.eq .zero (.succ .zero)) = true := rfl
  have hbad2 : StockArithmeticTerminal.bad (.conj (.number (.succ .zero)) (.eq .zero (.succ .zero))) = true := by
    change (StockArithmeticTerminal.bad (.number (.succ .zero)) || StockArithmeticTerminal.bad (.eq .zero (.succ .zero))) = true
    rw [hbad1, Bool.or_true]
  have hins1 : StockSponsor.inspectPair (.conj (.number (.succ .zero)) (.eq .zero (.succ .zero))) =
      StockSponsor.inspectPair (.eq .zero (.succ .zero)) := by
    unfold StockSponsor.inspectPair; rw [hbad1, hbad2]
  have hrhs : StockSponsor.desk (.neg eq01E) =
      .fn (StockSponsor.inspectPair (.eq .zero (.succ .zero)))
        [StockSponsor.stop,
         .fn (StockSponsor.inspectPair (.eq .zero (.succ .zero))) [StockSponsor.stop, StockSponsor.stop]] := by
    change StockSponsor.sink (.conj (.number .zero) (.conj (.number (.succ .zero)) (.eq .zero (.succ .zero)))) = _
    rw [sink_conj, sink_conj, hins1, sink_eq]
    change StockSponsor.V.fn _ [StockSponsor.sink (.all 1 _),
      StockSponsor.V.fn _ [StockSponsor.sink (.all 1 _), StockSponsor.stop]] = _
    rw [sink_all, sink_all]
  rw [hrhs]
  unfold sinkConjVM valFnM
  rw [value_fn, List.map_cons, List.map_cons, List.map_nil, value_fn,
    List.map_cons, List.map_cons, List.map_nil, vec_cons, vec_cons, vec_nil,
    vec_cons, vec_cons, vec_nil, inspectPairM_true_lit, stopVM_lit, ← lit_zero,
    consN_lit, consN_lit, node2_lit 2, consN_lit, consN_lit, node2_lit 2]

/-! ### Exact initial address, target roof, `storeAt`, and `init_price_planPR` -/

def addrM (p : M) : M := pairN p (pairN (emptyCtx (width p)) Z)

theorem addressPR_root (p : M) : at1 addressPR (root p) = addrM p := by
  unfold at1 addressPR addrM
  have hp0 : push (root p) Fin.elim0 0 = root p := rfl
  change eval (pair (StockIndexedUnifiedPRArithmetic.field (.proj 0) 1)
    (pair (StockIndexedUnifiedPRArithmetic.field (.proj 0) 0) (constant 0))) (push (root p) Fin.elim0) = _
  rw [pairE, pairE, field_model, field_model, constant_eval, lit_zero, Equations.proj, hp0]
  have h0 : StockWordFields.nth (root p) 0 = emptyCtx (width p) := headCons _ _
  have h1 : StockWordFields.nth (root p) 1 = p := by
    unfold root; simp [StockWordFields.nth, StockWordFields.tailN, headCons, tailCons]
  rw [h0, h1]

theorem goalPR_eval (p : M) : at1 goalPR p = lit codeGoal := by
  have hconst : ∀ (xs : List (PR 1)),
      (∀ x ∈ xs, ∀ w : M, at1 x w = at1 x Z) →
      ∀ w : M, at1 (StockSponsorOriginalRawProof.packed xs) w =
        at1 (StockSponsorOriginalRawProof.packed xs) Z := by
    intro xs hxs w
    induction xs with
    | nil => unfold at1 StockSponsorOriginalRawProof.packed; rw [Equations.zero, Equations.zero]
    | cons a as ih =>
      have ha := hxs a (List.mem_cons_self ..) w
      have has := ih (fun x hx => hxs x (List.mem_cons_of_mem _ hx))
      change eval (StockIndexedUnifiedPRPaint.pushPR a (StockSponsorOriginalRawProof.packed as)) (push w Fin.elim0) =
        eval (StockIndexedUnifiedPRPaint.pushPR a (StockSponsorOriginalRawProof.packed as)) (push Z Fin.elim0)
      rw [push_model, push_model]
      change consN (at1 a w) (at1 (StockSponsorOriginalRawProof.packed as) w) =
        consN (at1 a Z) (at1 (StockSponsorOriginalRawProof.packed as) Z)
      rw [ha, has]
  have hc0 : ∀ (t : Nat) (xs : List (PR 1)),
      (∀ x ∈ xs, ∀ w : M, at1 x w = at1 x Z) →
      ∀ w : M, at1 (StockSponsorOriginalRawProof.constructor t xs) w =
        at1 (StockSponsorOriginalRawProof.constructor t xs) Z := by
    intro t xs hxs w
    unfold at1 StockSponsorOriginalRawProof.constructor
    rw [incE, incE, pairE, pairE, constant_eval, constant_eval]
    exact congrArg (fun u => S (pairN (lit t) u)) (hconst xs hxs w)
  have h0 : ∀ w : M, at1 (PR.zero : PR 1) w = at1 (PR.zero : PR 1) Z :=
    fun _ => by unfold at1; rw [Equations.zero, Equations.zero]
  have h1 : ∀ w : M, at1 (StockSponsorOriginalRawProof.constructor 1 []) w =
      at1 (StockSponsorOriginalRawProof.constructor 1 []) Z :=
    hc0 1 [] (by simp)
  have hz : ∀ w : M, at1 StockSponsorOriginalRawProof.zeroTerm w =
      at1 StockSponsorOriginalRawProof.zeroTerm Z :=
    hc0 0 _ (by intro x hx; simp at hx; rw [hx]; exact h1)
  have ho : ∀ w : M, at1 StockSponsorOriginalRawProof.oneTerm w =
      at1 StockSponsorOriginalRawProof.oneTerm Z :=
    hc0 0 _ (by
      intro x hx; simp at hx; rw [hx]
      exact hc0 2 _ (by intro y hy; simp at hy; rw [hy]; exact h1))
  have heq : ∀ w : M, at1 StockSponsorOriginalRawProof.equation w =
      at1 StockSponsorOriginalRawProof.equation Z :=
    hc0 1 _ (by
      intro x hx; simp at hx
      rcases hx with rfl | rfl | rfl
      · exact h0
      · exact hz
      · exact ho)
  have hgoal : at1 goalPR p = at1 goalPR Z := by
    unfold at1 goalPR
    rw [incE, incE]
    congr 1
    exact hconst [.zero, StockSponsorOriginalRawProof.packed [StockSponsorOriginalRawProof.equation]]
      (by
        intro x hx; simp at hx
        rcases hx with rfl | rfl
        · exact h0
        · exact hconst _ (by intro y hy; simp at hy; rw [hy]; exact heq)) p
  rw [hgoal, ← lit_zero, at1_lit, goal_run 0]

private theorem code_some (x : Z3Source.Seq) : code (some x) = code x + 1 := rfl

theorem infer_root_eq (p : M) (ok : at1 provesPR p = O) :
    at1 StockIndexedSourcePRInferRoot.wholeInfer (root p) = lit (code contradiction) := by
  have ⟨hs, _⟩ := accepted_inference p ok
  rw [goalPR_eval p] at hs
  have hc : (lit codeGoal : M) = S (lit (code contradiction) : M) := by
    unfold codeGoal
    rw [code_some contradiction, lit_succ]
  rw [hc] at hs
  exact Equations.inj _ _ hs

def eq01Fm : Z3Source.Fm := .eq .nat (.num .zero) (.num (.succ .zero))

theorem target_root (p : M) (ok : at1 provesPR p = O) :
    at1 Occurrence.target.out.pr (addrM p) = rootRoofM := by
  let a := addrM p
  have hof : at1 Occurrence.inputWord.out.pr a = a := by
    unfold at1 Occurrence.inputWord Rep.ofInput StockSponsor.Static.input
    rw [Equations.proj]; rfl
  have hsec : at1 Occurrence.inputWord.second.out.pr a = G a := by
    change eval (right Occurrence.inputWord.out.pr) (push a Fin.elim0) = G a
    rw [rightE]; exact congrArg G hof
  have hscope : at1 Occurrence.inputWord.second.second.out.pr a = Z := by
    change eval (right Occurrence.inputWord.second.out.pr) (push a Fin.elim0) = Z
    rw [rightE]; change G (at1 Occurrence.inputWord.second.out.pr a) = Z
    rw [hsec]; unfold a addrM; rw [sndPair, sndPair]
  have hctx : at1 Occurrence.inputWord.second.first.out.pr a = emptyCtx (width p) := by
    change eval (left Occurrence.inputWord.second.out.pr) (push a Fin.elim0) = emptyCtx (width p)
    rw [leftE]; change F (at1 Occurrence.inputWord.second.out.pr a) = emptyCtx (width p)
    rw [hsec]; unfold a addrM; rw [sndPair, fstPair]
  have hfst : at1 Occurrence.inputWord.first.out.pr a = p := by
    change eval (left Occurrence.inputWord.out.pr) (push a Fin.elim0) = p
    rw [leftE]; change F (at1 Occurrence.inputWord.out.pr a) = p
    rw [hof]; unfold a addrM; exact fstPair _ _
  have hinf : at1 Occurrence.inferAt.out.pr a = lit (code contradiction) := by
    change eval (one StockIndexedSourcePRInferRoot.wholeInfer
      (consCode Occurrence.inputWord.second.first.out.pr
        (consCode Occurrence.inputWord.first.out.pr (constant 0)))) (push a Fin.elim0) = _
    rw [oneE, consCodeE, consCodeE, constant_eval, lit_zero]
    change at1 StockIndexedSourcePRInferRoot.wholeInfer
      (consN (at1 Occurrence.inputWord.second.first.out.pr a)
        (consN (at1 Occurrence.inputWord.first.out.pr a) Z)) = _
    rw [hctx, hfst]
    exact infer_root_eq p ok
  have hinf_shape : lit (code contradiction : Nat) =
      (consN Z (consN (consN (lit (code eq01Fm)) Z) Z) : M) := by
    have hseq : ∀ (x y : List Z3Source.Fm),
        code (Z3Source.Seq.mk x y) =
          Aperture.KB.pack [Aperture.KB.pack (x.map code), Aperture.KB.pack (y.map code)] :=
      fun _ _ => rfl
    have hpnil : Aperture.KB.pack [] = 0 := rfl
    have hpcons : ∀ (u : Nat) (us : List Nat),
        Aperture.KB.pack (u :: us) = Aperture.Batch.encode u (Aperture.KB.pack us) + 1 :=
      fun _ _ => rfl
    have hc : code contradiction =
        Aperture.Batch.encode 0 (Aperture.Batch.encode (Aperture.Batch.encode (code eq01Fm) 0 + 1) 0 + 1) + 1 := by
      unfold contradiction
      change code (Z3Source.Seq.mk [] [eq01Fm]) = _
      rw [hseq, List.map_nil, List.map_cons, List.map_nil, hpcons, hpcons, hpcons, hpnil]
    rw [hc, ← consN_lit, ← consN_lit, ← consN_lit, lit_zero]
  have hhdr : at1 (Occurrence.inputWord.second.second.Scope_header Occurrence.inputWord.second.first).out.pr a = Z := by
    have hkeys : at1 Occurrence.inputWord.second.first.Scope_keys.out.pr a = Z :=
      Scope_keys_empty Occurrence.inputWord.second.first hctx
    have hsh : ∀ {X : Type} {u : X → Nat} {l : X → StockSponsor.Static.Scope} {c : X → Z3Source.Ctx}
        (pl : Rep u l) (pc : Rep u c) (z : M),
        at1 pc.Scope_keys.out.pr z = Z → at1 (pl.Scope_header pc).out.pr z = Z := by
      intro X u l c pl pc z hk
      unfold at1 Rep.Scope_header Rep.change Rep.tabulate StockSponsor.Static.Calc.change
        StockSponsor.Static.Calc.combine
      dsimp only
      rw [twoE]
      change at2 (mapVec _) (at1 pc.Scope_keys.out.pr z) _ = Z
      rw [hk, mapVec_Z]
    exact hsh _ _ a hkeys
  have hant : at1 Occurrence.inferAt.Seq_ant.out.pr a = Z := by
    unfold at1 Rep.Seq_ant Rep.extract StockSponsor.Static.Calc.atField StockSponsor.Static.Calc.change
    rw [fieldE]; change fieldM (at1 Occurrence.inferAt.out.pr a) 0 = Z
    rw [hinf, hinf_shape, fieldM_cons_zero]
  have hsuc : at1 Occurrence.inferAt.Seq_suc.out.pr a = consN (lit (code eq01Fm)) Z := by
    unfold at1 Rep.Seq_suc Rep.extract StockSponsor.Static.Calc.atField StockSponsor.Static.Calc.change
    rw [fieldE]; change fieldM (at1 Occurrence.inferAt.out.pr a) 1 = _
    rw [hinf, hinf_shape, fieldM_cons_succ, fieldM_cons_zero]
  let t := (Occurrence.inputWord.second.second.param Z3Source.Fm).Scope_expression
    (Rep.item (A := Z3Source.Fm) Occurrence.key)
  have hroof : ∀ {X : Type} {u : X → Nat} {l : X → StockSponsor.Static.Scope}
      {c : X → Z3Source.Ctx} {q : X → Z3Source.Seq}
      (pl : Rep u l) (pc : Rep u c) (pq : Rep u q) (z : M),
      let expr := (pl.param Z3Source.Fm).Scope_expression (Rep.item (A := Z3Source.Fm) u)
      at1 (pl.Scope_roof pc pq).out.pr z =
        catM (catM (at1 (pl.Scope_header pc).out.pr z)
          (at2 (mapVec (binary expr.Signed_pos.out.pr)) (at1 pq.Seq_ant.out.pr z) z))
          (at2 (mapVec (binary expr.Signed_neg.out.pr)) (at1 pq.Seq_suc.out.pr z) z) := by
    intro X u l c q pl pc pq z expr
    unfold at1 Rep.Scope_roof Rep.append Rep.tabulate
      StockSponsor.Static.Calc.combine StockSponsor.Static.input
    dsimp only
    have hp0 : push z Fin.elim0 0 = z := rfl
    rw [twoE, twoE, twoE, twoE, Equations.proj, hp0]; rfl
  have hfm : at2 (binary t.Signed_neg.out.pr) (lit (code eq01Fm)) a = sNegM eq01M := by
    have hexpr : at1 t.out.pr (pairN (lit (code eq01Fm)) a) = eq01M := by
      have hstep : ∀ {X : Type} {u : X → Nat} {l : X → StockSponsor.Static.Scope} {f : X → Z3Source.Fm}
          (pl : Rep u l) (pf : Rep u f) (z : M),
          at1 (pl.Scope_expression pf).out.pr z =
            at1 (StockSponsor.Static.FmRec.run Scope.formulas).out.pr (pairN (at1 pf.out.pr z) (at1 pl.out.pr z)) := by
        intro X u l f pl pf z
        change eval (one (StockSponsor.Static.FmRec.run Scope.formulas).out.pr (pair pf.out.pr pl.out.pr))
          (push z Fin.elim0) = _
        rw [oneE, pairE]; rfl
      rw [hstep]
      have hf_item : at1 (Rep.item (A := Z3Source.Fm) Occurrence.key).out.pr (pairN (lit (code eq01Fm)) a) =
          lit (code eq01Fm) := by
        change eval (left (.proj 0)) (push (pairN (lit (code eq01Fm)) a) Fin.elim0) = _
        have hp0 : push (pairN (lit (code eq01Fm)) a) Fin.elim0 0 = pairN (lit (code eq01Fm)) a := rfl
        rw [leftE, Equations.proj, hp0, fstPair]
      have hl_param : at1 (Occurrence.inputWord.second.second.param Z3Source.Fm).out.pr
          (pairN (lit (code eq01Fm)) a) = Z := by
        change eval (one Occurrence.inputWord.second.second.out.pr (right (.proj 0)))
          (push (pairN (lit (code eq01Fm)) a) Fin.elim0) = Z
        have hp0 : push (pairN (lit (code eq01Fm)) a) Fin.elim0 0 = pairN (lit (code eq01Fm)) a := rfl
        rw [oneE, rightE, Equations.proj, hp0, sndPair]
        exact hscope
      rw [hf_item, hl_param, ← lit_zero, pairN_lit, at1_lit]
      have hrun := (StockSponsor.Static.FmRec.run Scope.formulas).out.run (eq01Fm, ([] : StockSponsor.Static.Scope))
      change lit (Aperture.Code.unary (StockSponsor.Static.FmRec.run Scope.formulas).out.pr
        (code (eq01Fm, ([] : StockSponsor.Static.Scope)))) = eq01M
      have heq01 : Scope.expression ([] : StockSponsor.Static.Scope) eq01Fm = eq01E := rfl
      rw [hrun]
      change lit (StockIndexedUnifiedPRPaint.termWord (Scope.expression ([] : StockSponsor.Static.Scope) eq01Fm)) = eq01M
      rw [heq01]; rfl
    have hneg : ∀ {X : Type} {u : X → Nat} {e : X → RichGentzen.E} (pe : Rep u e) (z : M),
        at1 pe.Signed_neg.out.pr z = sNegM (at1 pe.out.pr z) := by
      intro X u e pe z
      unfold at1 Rep.Signed_neg StockSponsor.Static.args1 StockSponsor.Static.Calc.succ
        StockSponsor.Static.Calc.zip StockSponsor.Static.K
      dsimp only
      rw [incE, pairE, constant_eval, incE, pairE, constant_eval, lit_zero]; rfl
    have hbin : ∀ (f : PR 1) (x y : M), at2 (binary f) x y = at1 f (pairN x y) := by
      intro f x y; unfold at2 binary
      have hp0 : push x (push y Fin.elim0) 0 = x := rfl
      have hp1 : push x (push y Fin.elim0) 1 = y := rfl
      rw [oneE, pairE, Equations.proj, Equations.proj, hp0, hp1]
    rw [hbin, hneg, hexpr]
  change at1 (Occurrence.inputWord.second.second.Scope_roof Occurrence.inputWord.second.first Occurrence.inferAt).out.pr a = rootRoofM
  rw [hroof]
  rw [hhdr, hant, hsuc, mapVec_Z, mapVec_cons, mapVec_Z, hfm, catM_Z, catM_Z]
  rfl

private theorem seat_eval_neg {X : Type} {u : X → Nat} {x : X → Signed} (a : Rep u x) {z e : M}
    (ha : at1 a.out.pr z = sNegM e) :
    at1 a.seat.out.pr z = at1 StockSponsor.Static.Sink.fields.out.pr e := by
  change eval (eqIf (StockIndexedUnifiedPRArithmetic.field a.out.pr 0) (constant 17)
    (Rep.fixed (u := u) (StockSponsor.Arg.one .stop .unit)).out.pr
    (one StockSponsor.Static.Sink.fields.out.pr (StockIndexedUnifiedPRArithmetic.field a.out.pr 1)))
    (push z Fin.elim0) = _
  rw [eqIfDiff]
  · rw [oneE, fieldE]
    change at1 StockSponsor.Static.Sink.fields.out.pr (fieldM (at1 a.out.pr z) 1) = _
    rw [ha, sNegM, fieldM_node1_1]
  · rw [fieldE, constant_eval]
    change fieldM (at1 a.out.pr z) 0 ≠ lit 17
    rw [ha, sNegM, fieldM_node1_0]
    exact lit_ne (by decide)

theorem init_price_planPR (p : M) (ok : at1 provesPR p = O) :
    at2 fillPR (at1 planPR (addrM p)) (seatsM rootRoofM) = at1 closedPR p := by
  rw [exact_closed p ok]
  have himg : at1 rootImagePR (root p) =
      node2M 5 (at1 planPR (addrM p))
        (at1 (Rep.storeAt (f := Occurrence.frame) Occurrence.target).pr (addrM p)) := by
    unfold at1 rootImagePR StockSponsor.Static.fromRoot
    rw [oneE]
    change at1 atImage.pr (at1 addressPR (root p)) = _
    rw [addressPR_root p]
    change eval (consCode (constant 5)
      (consCode planPR (consCode (Rep.storeAt (f := Occurrence.frame) Occurrence.target).pr (constant 0))))
      (push (addrM p) Fin.elim0) = _
    rw [consCodeE, consCodeE, consCodeE, constant_eval, constant_eval, lit_zero]
    rfl
  rw [himg]
  have hload : ∀ pl st : M, at1 loadPR (node2M 5 pl st) = at2 fillPR pl st := fun pl st => by
    unfold at1 loadPR
    have hp0 : push (node2M 5 pl st) Fin.elim0 0 = node2M 5 pl st := rfl
    rw [twoE, fieldE, fieldE, Equations.proj, hp0, fieldM_node2_1, fieldM_node2_2]
  rw [hload]
  congr 1
  have hst : at1 (Rep.storeAt (f := Occurrence.frame) Occurrence.target).pr (addrM p) =
      at2 (mapVec (binary (Rep.deskAt (X := Signed × StockSponsor.Static.Occurrence)
        (u := fun z => Aperture.Batch.encode (code z.1) z.2.key)
        (Rep.item (A := Signed) Occurrence.key)).pr))
        (at1 Occurrence.target.out.pr (addrM p)) (addrM p) := by
    unfold at1 Rep.storeAt Rep.tabulate StockSponsor.Static.Calc.change StockSponsor.Static.Calc.combine
      StockSponsor.Static.input
    have hp0 : push (addrM p) Fin.elim0 0 = addrM p := rfl
    rw [twoE, Equations.proj, hp0]; rfl
  rw [hst, target_root p ok, rootRoofM, mapVec_cons, mapVec_Z]
  have hdesk : at2 (binary (Rep.deskAt (X := Signed × StockSponsor.Static.Occurrence)
      (u := fun z => Aperture.Batch.encode (code z.1) z.2.key)
      (Rep.item (A := Signed) Occurrence.key)).pr) (sNegM eq01M) (addrM p) =
      lit (StockSponsor.Number.value (StockSponsor.desk (.neg eq01E))) := by
    have hitem : at1 (Rep.item (A := Signed) Occurrence.key).out.pr (pairN (sNegM (eq01M : M)) (addrM p)) =
        sNegM eq01M := by
      change eval (left (.proj 0)) (push (pairN (sNegM (eq01M : M)) (addrM p)) Fin.elim0) = sNegM eq01M
      have hp0 : push (pairN (sNegM (eq01M : M)) (addrM p)) Fin.elim0 0 = pairN (sNegM eq01M) (addrM p) := rfl
      rw [leftE, Equations.proj, hp0, fstPair]
    have hid : at1 (Rep.ofInput (X := Signed) id).out.pr (sNegM (eq01M : M)) = sNegM eq01M := by
      unfold at1 Rep.ofInput StockSponsor.Static.input
      rw [Equations.proj]; rfl
    have hfst : at2 (binary (Rep.deskAt (X := Signed × StockSponsor.Static.Occurrence)
        (u := fun z => Aperture.Batch.encode (code z.1) z.2.key)
        (Rep.item (A := Signed) Occurrence.key)).pr) (sNegM eq01M) (addrM p) =
        at1 (Rep.deskAt (X := Signed) (u := code) (Rep.ofInput id)).pr (sNegM eq01M) := by
      have harg :
          at1 (Rep.seat (X := Signed × StockSponsor.Static.Occurrence)
            (u := fun z => Aperture.Batch.encode (code z.1) z.2.key)
            (Rep.item (A := Signed) Occurrence.key)).out.pr (pairN (sNegM eq01M) (addrM p)) =
          at1 (Rep.seat (X := Signed) (u := code) (Rep.ofInput id)).out.pr (sNegM eq01M) := by
        rw [seat_eval_neg _ hitem, seat_eval_neg _ hid]
      have hdesk_eval : ∀ {X : Type} {u : X → Nat} {x : X → Signed} (pa : Rep u x) (z : M),
          at1 pa.deskAt.pr z = at2 fillPR (at1 pa.seat.out.pr z) Z := by
        intro X u x pa z
        change eval (two fillPR pa.seat.out.pr (constant 0)) (push z Fin.elim0) = _
        rw [twoE, constant_eval, lit_zero]; rfl
      have hbin : ∀ (f : PR 1) (x y : M), at2 (binary f) x y = at1 f (pairN x y) := by
        intro f x y; unfold at2 binary
        have hp0 : push x (push y Fin.elim0) 0 = x := rfl
        have hp1 : push x (push y Fin.elim0) 1 = y := rfl
        rw [oneE, pairE, Equations.proj, Equations.proj, hp0, hp1]
      rw [hbin, hdesk_eval, hdesk_eval, harg]
    rw [hfst]
    have hs_lit : (sNegM eq01M : M) = lit (code (Signed.neg eq01E)) := by
      unfold sNegM eq01M; exact node1_lit 18 _
    rw [hs_lit, at1_lit, (Rep.deskAt (X := Signed) (u := code) (Rep.ofInput id)).run (.neg eq01E)]
    rfl
  rw [hdesk, seatsM, mapM_cons, mapM_Z]
  change consN (deskM (sNegM eq01M)) Z = _
  rw [deskM_neg, sinkM_eq01M_lit]

#print axioms eval_lit
#print axioms Scope_keys_empty
#print axioms init_bad_root
#print axioms init_canon_root
#print axioms sinkM_eq01M_lit
#print axioms target_root
#print axioms init_price_planPR

end StockSponsor.PRA
