import StockSponsorPRATerminal
import SourceProofTransport.Sponsor.StockSponsorFolds

/-!
**Search terms** · arbitrary PRA model | StockSponsor.Static machine |
tick | period | close | stack-suffix framing | firstEmptyPR | stack fuel |
LocalM | Clause.bind | Branch.either | dispatch | caseTag | mapVec |
Graph.Numeric.rev | Graph.Numeric.cat | foldStep

Universal arbitrary-PRA-model semantics for the `StockSponsor.Static`
primitive-recursive compiler DSL (`tick`, `period`, `close`, `Clause.bind`,
`Branch.either`, `dispatch`, `caseTag`, `foldStep`, `mapVec`, `Graph.Numeric.rev`,
`Graph.Numeric.cat`).

Every induction uses strictly quantifier-free `Model.induction` (or
`strong_induction`), with zero universal quantifiers inside induction predicates:
1. Stack-suffix framing (`tick_frame_append`) relates `run (tick entry turn)` on
   `state (app u K) y` to `state u y` up to the PR-computed first-empty time
   `firstEmptyM`.
2. `clause_unfold_M` derives both termination (`Terminates`) and the exact
   one-step recursive unfolding equation `closeVal ... x = y` from `LocalM`.
3. `terminates_by_stack` gives a single quantifier-free forward stack-fuel
   induction proving termination and any QF postcondition even when auxiliary
   environments (`C`, `scope`, frames) grow across recursive calls.
-/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.PRA
open Aperture.Bridge (PR)
open Aperture.Code (one two inc pred chooseZero add sub eqIf ltIf pair first second hd tl
  left right constant consCode iterate)
open Aperture.PRA
open Aperture.PRA.StockPairRaw (cons_eta head_zero tail_zero)
open Aperture.PRA.StockWordFields (push_model const_model tail_model head_model)
open Aperture.PRA.StockRawAppend (value_model app appPR app_exact app_zero app_cons)
open StockIndexedUnifiedPRScaffold (iteratePR tailPR valuePR)
open StockIndexedUnifiedPRRawRoles (lenPR)
open StockIndexedUnifiedPRTableAt (tableAt)
open StockIndexedUnifiedPRRawPaintRows (mapStep mapVec)
open StockSponsor.Graph.Numeric (scan rev cat)
open StockSponsor.Static (done call state push launch tick period budget wrapResult join
  Branch dispatch caseTag foldStep Clause Calc close)

attribute [local instance] Classical.propDecidable

variable {M : Type} [Ops M] [Model M]

/-! ### Elementary `Aperture.Code` and `run` lemmas in arbitrary PRA models -/

theorem constant_eval {k : Nat} (n : Nat) (v : Fin k → M) :
    eval (constant n : PR k) v = lit n := by
  induction n with
  | zero => exact Equations.zero v
  | succ n ih =>
    change eval (inc (constant n)) v = S (lit n)
    rw [incE, ih]

theorem leftE (p : PR 1) (v : Fin 1 → M) : eval (left p) v = F (eval p v) := by
  unfold left; rw [oneE, fE]

theorem rightE (p : PR 1) (v : Fin 1 → M) : eval (right p) v = G (eval p v) := by
  unfold right; rw [oneE, gE]

theorem consCodeE (a b : PR 1) (v : Fin 1 → M) :
    eval (consCode a b) v = consN (eval a v) (eval b v) := by
  unfold consCode; rw [incE, pairE]; rfl

theorem onePredE {k : Nat} (p : PR k) (v : Fin k → M) : eval (one pred p) v = Aperture.PRA.P (eval p v) := by
  rw [oneE, predE]

theorem condO (a b : M) : cond (O : M) a b = b := condS Z a b

theorem not_succ_le_self (x : M) : ¬ (S x ≤ₚ x) := by
  have hne : ∀ (y d : M), S y ⊕ₚ d ≠ y := fun y d => by
    refine Model.induction (fun z => S z ⊕ₚ d ≠ z) (by pra_matrix) ?_ ?_ y
    · rw [addSucc]; exact Equations.nz _
    · intro z ih h; rw [addSucc] at h; exact ih (Equations.inj _ _ h)
  intro h
  exact hne x (x ⊖ₚ S x) (invSub (S x) x h)

theorem lt_not_le {a b : M} (h1 : a <ₚ b) (h2 : b ≤ₚ a) : False :=
  not_succ_le_self a (leTrans h1 h2)

theorem iterate_eq_run (f : PR 1) (n s : M) : at2 (iterate f) n s = run f n s := by
  refine Model.induction (fun i => at2 (iterate f) i s = run f i s)
    (by unfold at2 run; pra_matrix) ?_ ?_ n
  · unfold at2 iterate; rw [Equations.recZ, Equations.proj, runZ]; rfl
  · intro i ih
    change eval (iterate f) (push (S i) (push s Fin.elim0)) = run f (S i) s
    unfold iterate at ih ⊢
    rw [Equations.recS, oneE, Equations.proj, runS]
    exact congrArg (at1 f) ih

theorem iteratePR_eq_run (f : PR 1) (n s : M) : at2 (iteratePR f) n s = run f n s := by
  unfold iteratePR; exact iterate_eq_run f n s

theorem run_idle (f : PR 1) {s : M} (h : at1 f s = s) (n : M) : run f n s = s := by
  refine Model.induction (fun i => run f i s = s) (by unfold run; pra_matrix) ?_ ?_ n
  · exact runZ f s
  · intro i ih; rw [runS, ih, h]

theorem run_add (f : PR 1) (a b s : M) : run f (a ⊕ₚ b) s = run f b (run f a s) := by
  refine Model.induction (fun i => run f (a ⊕ₚ i) s = run f i (run f a s))
    (by unfold run; pra_matrix) ?_ ?_ b
  · rw [addZ, runZ]
  · intro i ih; rw [addS, runS, ih, runS]

theorem run_step_front (f : PR 1) (n s : M) : run f (S n) s = run f n (at1 f s) := by
  have h : S n = O ⊕ₚ n := by rw [O, addSucc, addZero]
  rw [h, run_add, O, runS, runZ]

theorem add_le_add_M {a b c d : M} (h1 : a ≤ₚ b) (h2 : c ≤ₚ d) : a ⊕ₚ c ≤ₚ b ⊕ₚ d := by
  have h1' : a ⊕ₚ c ≤ₚ b ⊕ₚ c := by
    rw [← invSub a b h1, addAssoc, addComm (b ⊖ₚ a) c, ← addAssoc]
    exact leParts _ _
  have h2' : b ⊕ₚ c ≤ₚ b ⊕ₚ d := by
    rw [← invSub c d h2, ← addAssoc]
    exact leParts _ _
  exact leTrans h1' h2'

theorem add_le_right_cancel {a b c : M} (h : a ⊕ₚ c ≤ₚ b ⊕ₚ c) : a ≤ₚ b := by
  rcases leOrLt a b with hle | hlt
  · exact hle
  · exfalso
    have h1 : S (b ⊕ₚ c) ≤ₚ a ⊕ₚ c := by
      rw [← addSucc]
      exact add_le_add_M hlt (leR c)
    exact lt_not_le h1 h

theorem timesM_mono_right (a : M) {b c : M} (h : b ≤ₚ c) : timesM a b ≤ₚ timesM a c := by
  refine Model.induction (fun x => timesM x b ≤ₚ timesM x c)
    (by unfold LEq timesM; pra_matrix) ?_ ?_ a
  · rw [timesM_Z_left, timesM_Z_left]; exact leR Z
  · intro x ih; rw [timesM_S_left, timesM_S_left]; exact add_le_add_M h ih

theorem timesM_mono_left {a b : M} (h : a ≤ₚ b) (c : M) : timesM a c ≤ₚ timesM b c := by
  rw [← invSub a b h, addComm a (b ⊖ₚ a)]
  refine Model.induction (fun d => timesM a c ≤ₚ timesM (d ⊕ₚ a) c)
    (by unfold LEq timesM; pra_matrix) ?_ ?_ (b ⊖ₚ a)
  · rw [addZero]; exact leR _
  · intro d ih; rw [addSucc, timesM_S_left]; exact leTrans ih (leParts' _ _)

theorem timesM_add_left (a b c : M) : timesM (a ⊕ₚ b) c = timesM a c ⊕ₚ timesM b c := by
  refine Model.induction (fun x => timesM (x ⊕ₚ b) c = timesM x c ⊕ₚ timesM b c)
    (by unfold timesM; pra_matrix) ?_ ?_ a
  · rw [addZero, timesM_Z_left, addZero]
  · intro x ih; rw [addSucc, timesM_S_left, timesM_S_left, ih, addAssoc]

theorem le_zero_eq {a : M} (h : a ≤ₚ Z) : a = Z := by
  by_cases hz : a = Z
  · exact hz
  · exfalso; rw [← pos hz] at h; exact lt_not_le h (leZ _)

theorem le_antisym_M {a b : M} (h1 : a ≤ₚ b) (h2 : b ≤ₚ a) : a = b := by
  have hsum : ((b ⊖ₚ a) ⊕ₚ (a ⊖ₚ b)) ⊕ₚ a = Z ⊕ₚ a := by
    rw [addZero, addComm ((b ⊖ₚ a) ⊕ₚ (a ⊖ₚ b)) a, ← addAssoc, invSub a b h1, invSub b a h2]
  have hle : ((b ⊖ₚ a) ⊕ₚ (a ⊖ₚ b)) ⊕ₚ a ≤ₚ Z ⊕ₚ a := by rw [hsum]; exact leR _
  have hz : (b ⊖ₚ a) ⊕ₚ (a ⊖ₚ b) = Z := le_zero_eq (add_le_right_cancel hle)
  have hba : b ⊖ₚ a = Z := le_zero_eq (hz ▸ leParts (b ⊖ₚ a) (a ⊖ₚ b))
  have hi := invSub a b h1
  rwa [hba, addZ] at hi

/-! ### `Graph.Numeric.rev` and `Graph.Numeric.cat` in arbitrary PRA models -/

def revM (w s : M) : M := at2 rev w s
def catM (w s : M) : M := at2 cat w s

theorem scan_Z (s : M) : at1 scan (pairN Z s) = pairN Z s := by
  unfold at1 scan
  have hp0 : push (pairN Z s) Fin.elim0 0 = pairN Z s := rfl
  rw [chooseE, leftE, Equations.proj, hp0, fstPair, condZ]

theorem scan_cons (a w s : M) : at1 scan (pairN (consN a w) s) = pairN w (consN a s) := by
  unfold at1 scan
  have hp0 : push (pairN (consN a w) s) Fin.elim0 0 = pairN (consN a w) s := rfl
  rw [chooseE, leftE, Equations.proj, hp0, fstPair]
  change cond (S (pairN a w)) _ _ = _
  rw [condS, pairE, tailE, leftE, Equations.proj, hp0, fstPair, tailCons,
    incE, pairE, headE, leftE, Equations.proj, hp0, fstPair, headCons,
    rightE, Equations.proj, hp0, sndPair]
  rfl

theorem scan_done (w s : M) : F (run scan w (pairN w s)) = Z := by
  have hinv : ∀ t : M, t ≤ₚ w →
      F (run scan t (pairN w s)) = Z ∨ F (run scan t (pairN w s)) ⊕ₚ t ≤ₚ w := by
    refine Model.induction (fun t => t ≤ₚ w →
        F (run scan t (pairN w s)) = Z ∨ F (run scan t (pairN w s)) ⊕ₚ t ≤ₚ w)
      (by unfold LEq run; pra_matrix) ?_ ?_
    · intro _; rw [runZ, fstPair, addZ]; exact .inr (leR w)
    · intro t ih hSt
      have ht : t ≤ₚ w := leTrans (leStep t) hSt
      rcases ih ht with hz | hle
      · left
        have hp : run scan t (pairN w s) = pairN Z (G (run scan t (pairN w s))) := by
          rw [← hz, StockPairRaw.pair_eta]
        rw [runS, hp, scan_Z, fstPair]
      · by_cases hu : F (run scan t (pairN w s)) = Z
        · left
          have hp : run scan t (pairN w s) = pairN Z (G (run scan t (pairN w s))) := by
            rw [← hu, StockPairRaw.pair_eta]
          rw [runS, hp, scan_Z, fstPair]
        · right
          let u := F (run scan t (pairN w s))
          let v := G (run scan t (pairN w s))
          have hp : run scan t (pairN w s) = pairN (consN (Aperture.PRA.head u) (Aperture.PRA.tail u)) v := by
            rw [cons_eta u hu, StockPairRaw.pair_eta]
          rw [runS, hp, scan_cons, fstPair]
          have hlt : S (Aperture.PRA.tail u) ≤ₚ u := by
            conv => rhs; rw [← cons_eta u hu]
            exact consGrows (Aperture.PRA.head u) (Aperture.PRA.tail u)
          have h1 : Aperture.PRA.tail u ⊕ₚ S t ≤ₚ u ⊕ₚ t := by
            rw [addS, ← addSucc]
            exact add_le_add_M hlt (leR t)
          exact leTrans h1 hle
  rcases hinv w (leR w) with hz | hle
  · exact hz
  · exact le_zero_eq (add_le_right_cancel (by rwa [addZero]))

theorem scan_ge {w k : M} (s : M) (hle : w ≤ₚ k) :
    run scan k (pairN w s) = run scan w (pairN w s) := by
  rw [← invSub w k hle, run_add]
  have hidle : at1 scan (run scan w (pairN w s)) = run scan w (pairN w s) := by
    have h0 := scan_done w s
    conv => lhs; rw [← StockPairRaw.pair_eta (run scan w (pairN w s)), h0]
    rw [scan_Z, ← h0, StockPairRaw.pair_eta]
  exact run_idle scan hidle (k ⊖ₚ w)

theorem revM_eval (w s : M) : revM w s = G (run scan w (pairN w s)) := by
  unfold revM at2 rev
  have hp0 : push w (push s Fin.elim0) 0 = w := rfl
  have hp1 : push w (push s Fin.elim0) 1 = s := rfl
  rw [oneE, gE, twoE, Equations.proj, hp0, pairE, Equations.proj, Equations.proj, hp0, hp1]
  exact congrArg G (iterate_eq_run scan w (pairN w s))

theorem revM_Z (s : M) : revM Z s = s := by
  rw [revM_eval, runZ, sndPair]

theorem revM_cons (a w s : M) : revM (consN a w) s = revM w (consN a s) := by
  rw [revM_eval, revM_eval]
  have hlt : w ≤ₚ pairN a w := leTrans (leParts' a w) (StockPairRaw.pair_large a w)
  change G (run scan (S (pairN a w)) (pairN (consN a w) s)) = _
  rw [run_step_front, scan_cons, scan_ge _ hlt]

theorem catM_eq_app (w s : M) : catM w s = app w s := by
  have hcat : catM w s = revM (revM w Z) s := by
    unfold catM at2 cat
    have hp0 : push w (push s Fin.elim0) 0 = w := rfl
    have hp1 : push w (push s Fin.elim0) 1 = s := rfl
    rw [twoE, twoE, Equations.proj, Equations.proj, Equations.zero, hp0, hp1]
    rfl
  rw [hcat]
  have hinv : ∀ t : M, revM (G (run scan t (pairN w Z))) (app (F (run scan t (pairN w Z))) s) = app w s := by
    refine Model.induction (fun t =>
        revM (G (run scan t (pairN w Z))) (app (F (run scan t (pairN w Z))) s) = app w s)
      (by unfold revM run app StockRawAppend.table StockRawAppend.flow StockRawAppend.seed G; pra_matrix) ?_ ?_
    · rw [runZ, fstPair, sndPair, revM_Z]
    · intro t ih
      by_cases hu : F (run scan t (pairN w Z)) = Z
      · have hp : run scan t (pairN w Z) = pairN Z (G (run scan t (pairN w Z))) := by
          conv => lhs; rw [← StockPairRaw.pair_eta (run scan t (pairN w Z)), hu]
        rw [runS, hp, scan_Z, ← hp]; exact ih
      · let u := F (run scan t (pairN w Z))
        let v := G (run scan t (pairN w Z))
        have hp : run scan t (pairN w Z) = pairN (consN (Aperture.PRA.head u) (Aperture.PRA.tail u)) v := by
          rw [cons_eta u hu, StockPairRaw.pair_eta]
        rw [runS, hp, scan_cons, fstPair, sndPair, revM_cons]
        have hcons : consN (Aperture.PRA.head u) (app (Aperture.PRA.tail u) s) = app u s := by
          rw [← app_cons, cons_eta u hu]
        rw [hcons]; exact ih
  have hfin := hinv w
  rw [scan_done w Z, app_zero, ← revM_eval] at hfin
  exact hfin

theorem catM_Z (s : M) : catM Z s = s := by rw [catM_eq_app, app_zero]
theorem catM_cons (a w s : M) : catM (consN a w) s = consN a (catM w s) := by
  rw [catM_eq_app, catM_eq_app, app_cons]

/-! ### `mapVec`, `foldStep`, and `caseTag` in arbitrary PRA models -/

theorem mapVec_Z (f : PR 2) (cfg : M) : at2 (mapVec f) Z cfg = Z := by
  rw [mapVec, appendAt_eq]
  generalize at2 (tableAt (mapStep f)) Z cfg = tb
  change at3 (mapStep f) Z tb cfg = Z
  unfold at3 mapStep
  have hp0 : push Z (push tb (push cfg Fin.elim0)) 0 = Z := rfl
  rw [chooseE, Equations.proj, hp0, condZ, Equations.zero]

theorem mapVec_cons (f : PR 2) (a w cfg : M) :
    at2 (mapVec f) (consN a w) cfg = consN (at2 f a cfg) (at2 (mapVec f) w cfg) := by
  rw [mapVec, appendAt_eq]
  have hstep : ∀ tb : M, at3 (mapStep f) (consN a w) tb cfg =
      consN (at2 f a cfg) (valAtM (consN a w ⊖ₚ S w) tb) := by
    intro tb
    unfold at3 mapStep
    have hp0 : push (consN a w) (push tb (push cfg Fin.elim0)) 0 = consN a w := rfl
    have hp1 : push (consN a w) (push tb (push cfg Fin.elim0)) 1 = tb := rfl
    have hp2 : push (consN a w) (push tb (push cfg Fin.elim0)) 2 = cfg := rfl
    rw [chooseE, Equations.proj, hp0]
    change cond (S (pairN a w)) _ _ = _
    rw [condS, push_model, twoE, oneE, onePredE, Equations.proj, hp0, fE, Equations.proj, hp2,
      priorE, oneE, onePredE, Equations.proj, hp0, gE, Equations.proj, hp1]
    change consN (at2 f (F (Aperture.PRA.P (S (pairN a w)))) cfg)
      (valAtM (consN a w ⊖ₚ S (G (Aperture.PRA.P (S (pairN a w))))) tb) = _
    rw [predS, fstPair, sndPair]
  rw [hstep, priorM_tableAtM (mapStep f) cfg (consGrows a w)]

theorem mapVec_len (f : PR 2) (w cfg : M) : at1 lenPR (at2 (mapVec f) w cfg) = at1 lenPR w := by
  let q : PR 2 := eqIf (one lenPR (two (mapVec f) (.proj 0) (.proj 1))) (one lenPR (.proj 0)) .zero (inc .zero)
  have hq : ∀ x : M, at2 q x cfg = Z ↔ at1 lenPR (at2 (mapVec f) x cfg) = at1 lenPR x := by
    intro x; unfold at2 q
    have hp0 : push x (push cfg Fin.elim0) 0 = x := rfl
    have hp1 : push x (push cfg Fin.elim0) 1 = cfg := rfl
    by_cases h : at1 lenPR (at2 (mapVec f) x cfg) = at1 lenPR x
    · rw [eqIfSame _ _ _ _ _ (by rw [oneE, twoE, oneE, Equations.proj, Equations.proj, hp0, hp1]; exact h),
        Equations.zero]
      exact ⟨fun _ => h, fun _ => rfl⟩
    · rw [eqIfDiff _ _ _ _ _ (by rw [oneE, twoE, oneE, Equations.proj, Equations.proj, hp0, hp1]; exact h),
        incE, Equations.zero]
      exact ⟨fun e => False.elim (Equations.nz Z e), fun e => False.elim (h e)⟩
  refine (hq w).mp (strong_induction q cfg (fun x ih => ?_) w)
  rw [hq]
  by_cases hz : x = Z
  · rw [hz, mapVec_Z]
  · have htl : Aperture.PRA.tail x <ₚ x := by
      conv => rhs; rw [← cons_eta x hz]
      exact consGrows _ _
    have hih := (hq _).mp (ih _ htl)
    conv => lhs; rw [← cons_eta x hz, mapVec_cons, lenPR_cons, hih]
    conv => rhs; rw [← cons_eta x hz, lenPR_cons]

theorem foldStep_cons (p : PR 1) (x xs acc : M) :
    at1 (foldStep p) (pairN (consN x xs) acc) = pairN xs (at1 p (pairN x acc)) := by
  unfold at1 foldStep
  have hp0 : push (pairN (consN x xs) acc) Fin.elim0 0 = pairN (consN x xs) acc := rfl
  rw [pairE, tailE, leftE, Equations.proj, hp0, fstPair, tailCons,
    oneE, pairE, headE, leftE, Equations.proj, hp0, fstPair, headCons,
    rightE, Equations.proj, hp0, sndPair]; rfl

theorem foldLeft_Z (p : PR 1) (a : M) : run (foldStep p) (at1 lenPR Z) (pairN Z a) = pairN Z a := by
  rw [lenPR_Z, runZ]

theorem foldLeft_cons (p : PR 1) (x xs a : M) :
    run (foldStep p) (at1 lenPR (consN x xs)) (pairN (consN x xs) a) =
      run (foldStep p) (at1 lenPR xs) (pairN xs (at1 p (pairN x a))) := by
  rw [lenPR_cons, run_step_front, foldStep_cons]

theorem caseTag_hit {s f : PR 1} {z : M} {i : Nat} {fs : List (PR 1)}
    (ha : at1 s z = lit i) (he : fs[i]? = some f) :
    at1 (caseTag s fs) z = at1 f z := by
  induction fs generalizing s i with
  | nil => simp at he
  | cons p ps ih =>
    unfold at1 caseTag
    rw [chooseE]
    change cond (at1 s z) (at1 p z) (at1 (caseTag (one pred s) ps) z) = _
    rw [ha]
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at he
      rw [lit_zero, condZ, he]; rfl
    | succ i =>
      simp only [List.getElem?_cons_succ] at he
      rw [lit_succ, condS]
      exact ih (s := one pred s) (i := i)
        (by unfold at1; rw [onePredE]; change Aperture.PRA.P (at1 s z) = _; rw [ha, lit_succ, predS]) he

/-! ### `tick`, `period`, `LocalM`, `Branch`, `dispatch`, `Clause.bind` in arbitrary PRA models -/

def stateM (k y : M) : M := pairN k y
def pushM (s k : M) : M := consN s k
def launchM (entry : PR 1) (x k : M) : M := stateM (pushM (at1 entry x) k) Z
def doneM (y : M) : M := pairN Z y
def callM (x k : M) : M := pairN (S x) k

theorem tick_idle (entry turn : PR 1) (a : M) :
    at1 (tick entry turn) (stateM Z a) = stateM Z a := by
  unfold at1 tick stateM
  have hp0 : push (pairN Z a) Fin.elim0 0 = pairN Z a := rfl
  rw [chooseE, leftE, Equations.proj, hp0, fstPair, condZ]

theorem tick_returned (entry turn : PR 1) {i j a : M}
    (q : at1 turn (pairN i j) = doneM a) (k : M) :
    at1 (tick entry turn) (stateM (pushM i k) j) = stateM k a := by
  unfold at1 doneM at q
  unfold at1 tick stateM pushM
  have hp0 : push (pairN (consN i k) j) Fin.elim0 0 = pairN (consN i k) j := rfl
  have hres : eval (one turn (pair (hd (left (.proj 0))) (right (.proj 0))))
      (push (pairN (consN i k) j) Fin.elim0) = pairN Z a := by
    rw [oneE, pairE, headE, leftE, rightE, Equations.proj, hp0, fstPair, sndPair, headCons]
    exact q
  rw [chooseE, leftE, Equations.proj, hp0, fstPair]
  change cond (S (pairN i k)) _ _ = _
  rw [condS, chooseE, leftE, hres, fstPair, condZ, pairE, tailE, leftE, Equations.proj, hp0, fstPair,
    tailCons, rightE, hres, sndPair]

theorem tick_issued (entry turn : PR 1) {i j a b : M}
    (q : at1 turn (pairN i j) = callM a b) (k : M) :
    at1 (tick entry turn) (stateM (pushM i k) j) = launchM entry a (pushM b k) := by
  unfold at1 callM at q
  unfold at1 tick stateM pushM launchM
  have hp0 : push (pairN (consN i k) j) Fin.elim0 0 = pairN (consN i k) j := rfl
  have hres : eval (one turn (pair (hd (left (.proj 0))) (right (.proj 0))))
      (push (pairN (consN i k) j) Fin.elim0) = pairN (S a) b := by
    rw [oneE, pairE, headE, leftE, rightE, Equations.proj, hp0, fstPair, sndPair, headCons]
    exact q
  rw [chooseE, leftE, Equations.proj, hp0, fstPair]
  change cond (S (pairN i k)) _ _ = _
  rw [condS, chooseE, leftE, hres, fstPair, condS, pairE, consCodeE, oneE, onePredE, leftE, hres, fstPair,
    predS, consCodeE, rightE, hres, sndPair, tailE, leftE, Equations.proj, hp0, fstPair,
    tailCons, constant_eval, lit_zero]
  rfl

theorem periodM_Z (b : Nat) : at1 (period b) (Z : M) = Z := by
  unfold at1 period; rw [Equations.recZ, Equations.zero]

theorem periodM_S (b : Nat) (n : M) :
    at1 (period b) (S n) = S (timesM (lit b) (S (at1 (period b) n))) := by
  unfold at1 period
  rw [Equations.recS, incE, twoE, constant_eval, incE, Equations.proj]
  rfl

theorem periodM_mono (b : Nat) {n m : M} (h : n ≤ₚ m) :
    at1 (period b) n ≤ₚ at1 (period b) m := by
  rw [← invSub n m h, addComm n (m ⊖ₚ n)]
  refine Model.induction (fun d => at1 (period b) n ≤ₚ at1 (period b) (d ⊕ₚ n))
    (by unfold LEq; pra_matrix) ?_ ?_ (m ⊖ₚ n)
  · rw [addZero]; exact leR _
  · intro d ih
    rw [addSucc, periodM_S]
    cases b with
    | zero =>
      by_cases h0 : n = Z
      · rw [h0, periodM_Z]; exact leZ _
      · rw [← pos h0, periodM_S, lit_zero, timesM_Z_left, timesM_Z_left]; exact leR _
    | succ b' =>
      rw [lit_succ, timesM_S_left]
      exact leTrans ih (leTrans (leStep _) (leTrans (leParts _ _) (leStep _)))

/-- Arbitrary-PRA-model local clause execution trace (fixed finite `Nat` call depth `n`). -/
inductive LocalM (turn : PR 1) (R : M → M → Prop) : M → M → Nat → Prop where
  | ret {s y n} : at1 turn s = doneM y → LocalM turn R s y n
  | sub {s x k a y n} : at1 turn s = callM x k → R x a →
      LocalM turn R (pairN k a) y n → LocalM turn R s y (n + 1)

omit [Model M] in
theorem LocalM.weaken {turn : PR 1} {R S : M → M → Prop} {a b : M} {n i : Nat}
    (e : LocalM turn R a b n) (rel : ∀ x y, R x y → S x y) (le : n ≤ i) :
    LocalM turn S a b i := by
  induction e generalizing i with
  | ret h => exact .ret h
  | sub h q _ ih =>
    cases i with
    | zero => omega
    | succ i => exact .sub h (rel _ _ q) (ih (by omega))

theorem right_join_M {p mid q : PR 1} {R : M → M → Prop} {i j b : M} {n : Nat}
    (e : LocalM q R (pairN i j) b n) :
    LocalM (join p mid q) R (pairN (pairN O i) j) b n := by
  generalize h : pairN i j = v at e
  induction e generalizing i j with
  | @ret s y n eq =>
    subst h
    refine .ret ?_
    unfold at1 join wrapResult
    have hp0 : push (pairN (pairN O i) j) Fin.elim0 0 = pairN (pairN O i) j := rfl
    have hq : eval (one q (pair (right (left (.proj 0))) (right (.proj 0))))
        (push (pairN (pairN O i) j) Fin.elim0) = pairN Z y := by
      rw [oneE, pairE, rightE, leftE, rightE, Equations.proj, hp0, fstPair, sndPair, sndPair]
      exact eq
    rw [chooseE, leftE, leftE, Equations.proj, hp0, fstPair, fstPair, condO,
      chooseE, leftE, hq, fstPair, condZ, pairE, constant_eval, lit_zero, rightE, hq, sndPair]
    rfl
  | @sub s x k a y n eq u _ ih =>
    subst h
    refine .sub (x := x) (k := pairN O k) ?_ u (ih rfl)
    unfold at1 join wrapResult
    have hp0 : push (pairN (pairN O i) j) Fin.elim0 0 = pairN (pairN O i) j := rfl
    have hq : eval (one q (pair (right (left (.proj 0))) (right (.proj 0))))
        (push (pairN (pairN O i) j) Fin.elim0) = pairN (S x) k := by
      rw [oneE, pairE, rightE, leftE, rightE, Equations.proj, hp0, fstPair, sndPair, sndPair]
      exact eq
    rw [chooseE, leftE, leftE, Equations.proj, hp0, fstPair, fstPair, condO,
      chooseE, leftE, hq, fstPair, condS, pairE, leftE, hq, fstPair,
      pairE, constant_eval, lit_one, rightE, hq, sndPair]
    rfl

theorem left_join_M {p mid q : PR 1} {R : M → M → Prop} {c i j a b : M} {n d : Nat}
    (e : LocalM p R (pairN i j) a n)
    (tl : LocalM q R (pairN (at1 mid (pairN c a)) Z) b d) :
    LocalM (join p mid q) R (pairN (pairN Z (pairN c i)) j) b (n + d) := by
  generalize h : pairN i j = v at e
  induction e generalizing i j with
  | @ret s y n eq =>
    subst h
    have q' := right_join_M (p := p) (mid := mid) tl
    have same : at1 (join p mid q) (pairN (pairN Z (pairN c i)) j) =
        at1 (join p mid q) (pairN (pairN O (at1 mid (pairN c y))) Z) := by
      unfold at1 join wrapResult
      have hl : push (pairN (pairN Z (pairN c i)) j) Fin.elim0 0 = pairN (pairN Z (pairN c i)) j := rfl
      have hr : push (pairN (pairN O (at1 mid (pairN c y))) Z) Fin.elim0 0 =
          pairN (pairN O (at1 mid (pairN c y))) Z := rfl
      have hfirst : eval (one p (pair (right (right (left (.proj 0)))) (right (.proj 0))))
          (push (pairN (pairN Z (pairN c i)) j) Fin.elim0) = pairN Z y := by
        rw [oneE, pairE, rightE, rightE, leftE, rightE, Equations.proj, hl, fstPair, sndPair, sndPair, sndPair]
        exact eq
      have hsecL : eval (one q (pair (one mid (pair (left (right (left (.proj 0))))
          (right (one p (pair (right (right (left (.proj 0)))) (right (.proj 0))))))) (constant 0)))
          (push (pairN (pairN Z (pairN c i)) j) Fin.elim0) =
          at1 q (pairN (at1 mid (pairN c y)) Z) := by
        rw [oneE, pairE, oneE, pairE, leftE, rightE, leftE, Equations.proj, hl, fstPair, sndPair, fstPair,
          rightE, hfirst, sndPair, constant_eval, lit_zero]
      have hsecR : eval (one q (pair (right (left (.proj 0))) (right (.proj 0))))
          (push (pairN (pairN O (at1 mid (pairN c y))) Z) Fin.elim0) =
          at1 q (pairN (at1 mid (pairN c y)) Z) := by
        rw [oneE, pairE, rightE, leftE, rightE, Equations.proj, hr, fstPair, sndPair, sndPair]
      change eval (join p mid q) (push (pairN (pairN Z (pairN c i)) j) Fin.elim0) =
        eval (join p mid q) (push (pairN (pairN O (at1 mid (pairN c y))) Z) Fin.elim0)
      unfold join wrapResult
      rw [chooseE, leftE, leftE, Equations.proj, hl, fstPair, fstPair, condZ,
        chooseE, leftE, hfirst, fstPair, condZ,
        chooseE, leftE, hsecL,
        chooseE, leftE, leftE, Equations.proj, hr, fstPair, fstPair, condO,
        chooseE, leftE, hsecR]
      simp only [pairE, constant_eval, leftE, rightE, hsecL, hsecR]
    cases q' with
    | ret run => exact .ret (same.trans run)
    | sub run ask t =>
      exact .sub (same.trans run) ask (t.weaken (fun _ _ h => h) (Nat.le_add_left _ _))
  | @sub s x k a' y n eq u _ ih =>
    subst h
    rw [Nat.succ_add]
    refine .sub (x := x) (k := pairN Z (pairN c k)) ?_ u (ih tl rfl)
    unfold at1 join wrapResult
    have hl : push (pairN (pairN Z (pairN c i)) j) Fin.elim0 0 = pairN (pairN Z (pairN c i)) j := rfl
    have hfirst : eval (one p (pair (right (right (left (.proj 0)))) (right (.proj 0))))
        (push (pairN (pairN Z (pairN c i)) j) Fin.elim0) = pairN (S x) k := by
      rw [oneE, pairE, rightE, rightE, leftE, rightE, Equations.proj, hl, fstPair, sndPair, sndPair, sndPair]
      exact eq
    rw [chooseE, leftE, leftE, Equations.proj, hl, fstPair, fstPair, condZ,
      chooseE, leftE, hfirst, fstPair, condS, pairE, leftE, hfirst, fstPair,
      pairE, constant_eval, lit_zero, pairE, leftE, rightE, leftE, Equations.proj, hl,
      fstPair, sndPair, fstPair, rightE, hfirst, sndPair]
    rfl

def BranchHoldsM (b : Branch) (u : M) (R : M → M → Prop) (v : M) : Prop :=
  LocalM b.turn R (pairN (at1 b.entry u) Z) v b.bound

theorem branch_left_step_M {flag : PR 1} {l q : Branch} {R : M → M → Prop} {i j a : M} {n : Nat}
    (e : LocalM l.turn R (pairN i j) a n) :
    LocalM (Branch.either flag l q).turn R (pairN (pairN Z i) j) a n := by
  generalize h : pairN i j = v at e
  induction e generalizing i j with
  | @ret s y n eq =>
    subst h; refine .ret ?_
    unfold at1 Branch.either wrapResult
    have hp0 : push (pairN (pairN Z i) j) Fin.elim0 0 = pairN (pairN Z i) j := rfl
    have hl : eval (one l.turn (pair (right (left (.proj 0))) (right (.proj 0))))
        (push (pairN (pairN Z i) j) Fin.elim0) = pairN Z y := by
      rw [oneE, pairE, rightE, leftE, rightE, Equations.proj, hp0, fstPair, sndPair, sndPair]
      exact eq
    rw [chooseE, leftE, leftE, Equations.proj, hp0, fstPair, fstPair, condZ,
      chooseE, leftE, hl, fstPair, condZ, pairE, constant_eval, lit_zero, rightE, hl, sndPair]
    rfl
  | @sub s x k a' y n eq u _ ih =>
    subst h; refine .sub (x := x) (k := pairN Z k) ?_ u (ih rfl)
    unfold at1 Branch.either wrapResult
    have hp0 : push (pairN (pairN Z i) j) Fin.elim0 0 = pairN (pairN Z i) j := rfl
    have hl : eval (one l.turn (pair (right (left (.proj 0))) (right (.proj 0))))
        (push (pairN (pairN Z i) j) Fin.elim0) = pairN (S x) k := by
      rw [oneE, pairE, rightE, leftE, rightE, Equations.proj, hp0, fstPair, sndPair, sndPair]
      exact eq
    rw [chooseE, leftE, leftE, Equations.proj, hp0, fstPair, fstPair, condZ,
      chooseE, leftE, hl, fstPair, condS, pairE, leftE, hl, fstPair,
      pairE, constant_eval, lit_zero, rightE, hl, sndPair]
    rfl

theorem branch_right_step_M {flag : PR 1} {l q : Branch} {R : M → M → Prop} {i j a : M} {n : Nat}
    (e : LocalM q.turn R (pairN i j) a n) :
    LocalM (Branch.either flag l q).turn R (pairN (pairN O i) j) a n := by
  generalize h : pairN i j = v at e
  induction e generalizing i j with
  | @ret s y n eq =>
    subst h; refine .ret ?_
    unfold at1 Branch.either wrapResult
    have hp0 : push (pairN (pairN O i) j) Fin.elim0 0 = pairN (pairN O i) j := rfl
    have hr : eval (one q.turn (pair (right (left (.proj 0))) (right (.proj 0))))
        (push (pairN (pairN O i) j) Fin.elim0) = pairN Z y := by
      rw [oneE, pairE, rightE, leftE, rightE, Equations.proj, hp0, fstPair, sndPair, sndPair]
      exact eq
    rw [chooseE, leftE, leftE, Equations.proj, hp0, fstPair, fstPair, condO,
      chooseE, leftE, hr, fstPair, condZ, pairE, constant_eval, lit_zero, rightE, hr, sndPair]
    rfl
  | @sub s x k a' y n eq u _ ih =>
    subst h; refine .sub (x := x) (k := pairN O k) ?_ u (ih rfl)
    unfold at1 Branch.either wrapResult
    have hp0 : push (pairN (pairN O i) j) Fin.elim0 0 = pairN (pairN O i) j := rfl
    have hr : eval (one q.turn (pair (right (left (.proj 0))) (right (.proj 0))))
        (push (pairN (pairN O i) j) Fin.elim0) = pairN (S x) k := by
      rw [oneE, pairE, rightE, leftE, rightE, Equations.proj, hp0, fstPair, sndPair, sndPair]
      exact eq
    rw [chooseE, leftE, leftE, Equations.proj, hp0, fstPair, fstPair, condO,
      chooseE, leftE, hr, fstPair, condS, pairE, leftE, hr, fstPair,
      pairE, constant_eval, lit_one, rightE, hr, sndPair]
    rfl

theorem branch_first_M {flag : PR 1} {l q : Branch} {R : M → M → Prop} {a b : M}
    (h : at1 flag a = Z) (e : BranchHoldsM l a R b) :
    BranchHoldsM (Branch.either flag l q) a R b := by
  unfold BranchHoldsM at e ⊢
  have hentry : at1 (Branch.either flag l q).entry a = pairN Z (at1 l.entry a) := by
    unfold at1 Branch.either
    rw [chooseE]
    change cond (at1 flag a) (eval (pair (constant 0) l.entry) (push a Fin.elim0)) _ = _
    rw [h, condZ, pairE, constant_eval, lit_zero]
  rw [hentry]
  exact (branch_left_step_M e).weaken (fun _ _ h => h) (Nat.le_max_left _ _)

theorem branch_second_M {flag : PR 1} {l q : Branch} {R : M → M → Prop} {a b : M}
    (h : at1 flag a ≠ Z) (e : BranchHoldsM q a R b) :
    BranchHoldsM (Branch.either flag l q) a R b := by
  unfold BranchHoldsM at e ⊢
  have hentry : at1 (Branch.either flag l q).entry a = pairN O (at1 q.entry a) := by
    unfold at1 Branch.either
    rw [chooseE]
    change cond (at1 flag a) _ (eval (pair (constant 1) q.entry) (push a Fin.elim0)) = _
    rw [condNZ h, pairE, constant_eval, lit_one]
  rw [hentry]
  exact (branch_right_step_M e).weaken (fun _ _ h => h) (Nat.le_max_right _ _)

theorem dispatch_hit_M {flag : PR 1} {xs : List Branch} {l : Branch} {R : M → M → Prop}
    {a b : M} {i : Nat} (h : at1 flag a = lit i) (he : xs[i]? = some l)
    (t : BranchHoldsM l a R b) :
    BranchHoldsM (dispatch flag xs) a R b := by
  induction xs generalizing flag i with
  | nil => simp at he
  | cons x xs ih =>
    rw [dispatch]
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at he
      subst x
      exact branch_first_M (by rw [h, lit_zero]) t
    | succ i =>
      simp only [List.getElem?_cons_succ] at he
      exact branch_second_M (by rw [h, lit_succ]; exact Equations.nz _)
        (ih (flag := one pred flag) (i := i)
          (by unfold at1; rw [onePredE]; change Aperture.PRA.P (at1 flag a) = _; rw [h, lit_succ, predS]) he)

/-! ### Stack-suffix framing (`firstEmptyPR` and `tick_frame_append`) -/

/-- PR bounded search for the first step `m ≤ n` at which `F (run p m s0) = Z`.
State tuple: `pairN st (pairN found m)`. -/
def firstEmptyLoopPR (p : PR 1) : PR 2 :=
  let s0 : PR 1 := PR.proj 0
  let base : PR 1 := chooseZero (one Aperture.Code.first s0) (pair s0 (pair (inc .zero) .zero))
    (pair s0 (pair .zero (inc .zero)))
  let st : PR 3 := one Aperture.Code.first (.proj 0)
  let info : PR 3 := one Aperture.Code.second (.proj 0)
  let found : PR 3 := one Aperture.Code.first info
  let m : PR 3 := one Aperture.Code.second info
  let st' : PR 3 := one p st
  let n : PR 3 := PR.proj 1
  let step : PR 3 := chooseZero found
    (chooseZero (one Aperture.Code.first st') (pair st' (pair (inc .zero) (inc n)))
      (pair st' (pair .zero (inc (inc n)))))
    (pair st' (pair (inc .zero) m))
  PR.recN base step

def firstEmptyPR (p : PR 1) : PR 2 :=
  one Aperture.Code.second (one Aperture.Code.second (firstEmptyLoopPR p))

private theorem firstEmptyLoop_S (p : PR 1) (k s0 : M) :
    let prev := at2 (firstEmptyLoopPR p) k s0
    at2 (firstEmptyLoopPR p) (S k) s0 =
      cond (F (G prev))
        (cond (F (at1 p (F prev)))
          (pairN (at1 p (F prev)) (pairN O (S k)))
          (pairN (at1 p (F prev)) (pairN Z (S (S k)))))
        (pairN (at1 p (F prev)) (pairN O (G (G prev)))) := by
  intro prev
  have hrec : at2 (firstEmptyLoopPR p) (S k) s0 =
      eval (chooseZero (one Aperture.Code.first (one Aperture.Code.second (.proj 0)))
        (chooseZero (one Aperture.Code.first (one p (one Aperture.Code.first (.proj 0))))
          (pair (one p (one Aperture.Code.first (.proj 0))) (pair (inc .zero) (inc (.proj 1))))
          (pair (one p (one Aperture.Code.first (.proj 0))) (pair .zero (inc (inc (.proj 1))))))
        (pair (one p (one Aperture.Code.first (.proj 0)))
          (pair (inc .zero) (one Aperture.Code.second (one Aperture.Code.second (.proj 0))))))
        (push prev (push k (push s0 Fin.elim0))) := by
    change eval (firstEmptyLoopPR p) (push (S k) (push s0 Fin.elim0)) = _
    unfold firstEmptyLoopPR
    rw [Equations.recS]
    rfl
  rw [hrec]
  have ha0 : push prev (push k (push s0 Fin.elim0)) 0 = prev := rfl
  have ha1 : push prev (push k (push s0 Fin.elim0)) 1 = k := rfl
  simp only [chooseE, pairE, oneE, fE, gE, incE, Equations.proj, Equations.zero, ha0, ha1]
  rfl

private theorem firstEmptyLoop_spec (p : PR 1) (n s0 : M) :
    let r := at2 (firstEmptyLoopPR p) n s0
    F r = run p n s0 ∧
    ((F (G r) = O ∧ G (G r) ≤ₚ n ∧ F (run p (G (G r)) s0) = Z) ∨
     (F (G r) = Z ∧ G (G r) = S n)) := by
  refine Model.induction (fun k =>
      let r := at2 (firstEmptyLoopPR p) k s0
      F r = run p k s0 ∧
      ((F (G r) = O ∧ G (G r) ≤ₚ k ∧ F (run p (G (G r)) s0) = Z) ∨
       (F (G r) = Z ∧ G (G r) = S k)))
    (by unfold LEq at2 run; pra_matrix) ?_ ?_ n
  · dsimp only
    unfold at2 firstEmptyLoopPR
    rw [Equations.recZ, chooseE, oneE, fE, Equations.proj]
    have hp0 : push s0 Fin.elim0 0 = s0 := rfl
    rw [hp0]
    by_cases hz : F s0 = Z
    · rw [hz, condZ, pairE, pairE, Equations.proj, hp0, incE, Equations.zero, fstPair, sndPair,
        fstPair, sndPair, runZ]
      exact ⟨rfl, .inl ⟨rfl, leR Z, hz⟩⟩
    · rw [condNZ hz, pairE, pairE, Equations.proj, hp0, incE, Equations.zero, fstPair, sndPair,
        fstPair, sndPair, runZ]
      exact ⟨rfl, .inr ⟨rfl, rfl⟩⟩
  · intro k ih
    dsimp only at ih ⊢
    obtain ⟨hst, hst_info⟩ := ih
    rw [firstEmptyLoop_S p k s0, hst, ← runS]
    rcases hst_info with ⟨hf, hle, he⟩ | ⟨hf, _⟩
    · rw [hf, condO, fstPair, sndPair, fstPair, sndPair]
      exact ⟨rfl, .inl ⟨rfl, leTrans hle (leStep k), he⟩⟩
    · rw [hf, condZ]
      by_cases hnz : F (run p (S k) s0) = Z
      · rw [hnz, condZ, fstPair, sndPair, fstPair, sndPair]
        exact ⟨rfl, .inl ⟨rfl, leR (S k), hnz⟩⟩
      · rw [condNZ hnz, fstPair, sndPair, fstPair, sndPair]
        exact ⟨rfl, .inr ⟨rfl, rfl⟩⟩

private theorem firstEmptyLoop_minimal (p : PR 1) (n s0 j : M) :
    j ≤ₚ n → j <ₚ G (G (at2 (firstEmptyLoopPR p) n s0)) → F (run p j s0) ≠ Z := by
  refine Model.induction (fun k =>
      j ≤ₚ k → j <ₚ G (G (at2 (firstEmptyLoopPR p) k s0)) → F (run p j s0) ≠ Z)
    (by unfold LEq at2 run; pra_matrix) ?_ ?_ n
  · intro hj hlt
    have hjz : j = Z := le_zero_eq hj
    rw [hjz, runZ]
    unfold at2 firstEmptyLoopPR at hlt
    rw [Equations.recZ, chooseE, oneE, fE, Equations.proj] at hlt
    have hp0 : push s0 Fin.elim0 0 = s0 := rfl
    rw [hp0] at hlt
    intro hz
    rw [hz, condZ, pairE, pairE, incE, Equations.zero, sndPair, sndPair] at hlt
    exact lt_not_le hlt (leZ _)
  · intro k ih hj hlt
    have ⟨hst, hinfo⟩ := firstEmptyLoop_spec p k s0
    rw [firstEmptyLoop_S p k s0, hst, ← runS] at hlt
    rcases hinfo with ⟨hf, hle, _⟩ | ⟨hf, hm⟩
    · rw [hf, condO, sndPair, sndPair] at hlt
      exact ih (leTrans (leStep _) (leTrans hlt hle)) hlt
    · rw [hf, condZ] at hlt
      by_cases hjk : j ≤ₚ k
      · exact ih hjk (by rw [hm]; exact leSucc hjk)
      · have hjeq : j = S k := by
          rcases leOrLt j k with h1 | h1
          · exact False.elim (hjk h1)
          · exact le_antisym_M hj h1
        rw [hjeq]
        by_cases hz : F (run p (S k) s0) = Z
        · rw [hz, condZ, sndPair, sndPair] at hlt
          rw [hjeq] at hlt
          exact False.elim (lt_not_le hlt (leR _))
        · exact hz

theorem firstEmpty_spec (p : PR 1) {n s0 : M} (h : F (run p n s0) = Z) :
    let m := at2 (firstEmptyPR p) n s0
    m ≤ₚ n ∧ F (run p m s0) = Z ∧ ∀ j : M, j <ₚ m → F (run p j s0) ≠ Z := by
  intro m
  have hm_eq : m = G (G (at2 (firstEmptyLoopPR p) n s0)) := by
    unfold m at2 firstEmptyPR; rw [oneE, gE, oneE, gE]
  obtain ⟨_, hinfo⟩ := firstEmptyLoop_spec p n s0
  rcases hinfo with ⟨_, hle, hz⟩ | ⟨_, hSn⟩
  · refine ⟨hm_eq ▸ hle, hm_eq ▸ hz, fun j hlt => ?_⟩
    rw [hm_eq] at hlt
    exact firstEmptyLoop_minimal p n s0 j (leTrans (leStep _) (leTrans hlt hle)) hlt
  · exfalso
    have hlt : n <ₚ G (G (at2 (firstEmptyLoopPR p) n s0)) := by rw [hSn]; exact leR _
    exact firstEmptyLoop_minimal p n s0 n (leR n) hlt h

/-- Stack-suffix framing for `tick entry turn`: while the inner stack `u` is non-empty,
appending an arbitrary outer stack `K` commutes with `tick`. -/
theorem tick_step_append (entry turn : PR 1) {u y : M} (hu : u ≠ Z) (K : M) :
    let st' := at1 (tick entry turn) (stateM u y)
    at1 (tick entry turn) (stateM (app u K) y) = stateM (app (F st') K) (G st') := by
  intro st'
  have hua : app u K = consN (Aperture.PRA.head u) (app (Aperture.PRA.tail u) K) := by
    rw [← app_cons, cons_eta u hu]
  have hu' : u = consN (Aperture.PRA.head u) (Aperture.PRA.tail u) := (cons_eta u hu).symm
  let res := at1 turn (pairN (Aperture.PRA.head u) y)
  by_cases hp : F res = Z
  · have hq : at1 turn (pairN (Aperture.PRA.head u) y) = doneM (G res) := by
      unfold doneM; rw [← hp, StockPairRaw.pair_eta]
    have h1 : st' = stateM (Aperture.PRA.tail u) (G res) := by
      change at1 (tick entry turn) (stateM u y) = _
      conv => lhs; rw [hu']
      exact tick_returned entry turn hq (Aperture.PRA.tail u)
    rw [h1]; simp only [stateM, fstPair, sndPair, hua]
    exact tick_returned entry turn hq (app (Aperture.PRA.tail u) K)
  · have hq : at1 turn (pairN (Aperture.PRA.head u) y) = callM (Aperture.PRA.P (F res)) (G res) := by
      unfold callM; rw [pos hp, StockPairRaw.pair_eta]
    have h1 : st' = launchM entry (Aperture.PRA.P (F res)) (pushM (G res) (Aperture.PRA.tail u)) := by
      change at1 (tick entry turn) (stateM u y) = _
      conv => lhs; rw [hu']
      exact tick_issued entry turn hq (Aperture.PRA.tail u)
    rw [h1]; simp only [launchM, stateM, fstPair, sndPair, pushM, app_cons, hua]
    exact tick_issued entry turn hq (app (Aperture.PRA.tail u) K)

theorem tick_frame_append (entry turn : PR 1) {N u0 y0 : M}
    (hdone : F (run (tick entry turn) N (stateM u0 y0)) = Z) (K : M) :
    let m := at2 (firstEmptyPR (tick entry turn)) N (stateM u0 y0)
    m ≤ₚ N ∧
    run (tick entry turn) m (stateM (app u0 K) y0) =
      stateM K (G (run (tick entry turn) N (stateM u0 y0))) := by
  intro m
  obtain ⟨hle, hm_done, hm_min⟩ := firstEmpty_spec (tick entry turn) hdone
  have hwalk : ∀ t : M, t ≤ₚ m →
      run (tick entry turn) t (stateM (app u0 K) y0) =
        stateM (app (F (run (tick entry turn) t (stateM u0 y0))) K)
          (G (run (tick entry turn) t (stateM u0 y0))) := by
    refine Model.induction (fun t => t ≤ₚ m →
        run (tick entry turn) t (stateM (app u0 K) y0) =
          stateM (app (F (run (tick entry turn) t (stateM u0 y0))) K)
            (G (run (tick entry turn) t (stateM u0 y0))))
      (by unfold LEq run stateM app StockRawAppend.table StockRawAppend.flow StockRawAppend.seed G; pra_matrix) ?_ ?_
    · intro _; rw [runZ, runZ]; simp only [stateM, fstPair, sndPair]
    · intro t ih hSt
      have ht : t ≤ₚ m := leTrans (leStep t) hSt
      have hih := ih ht
      have hnz : F (run (tick entry turn) t (stateM u0 y0)) ≠ Z := hm_min t hSt
      rw [runS, hih, runS]
      have hst_eta : stateM (F (run (tick entry turn) t (stateM u0 y0)))
          (G (run (tick entry turn) t (stateM u0 y0))) = run (tick entry turn) t (stateM u0 y0) :=
        StockPairRaw.pair_eta _
      have hstep := tick_step_append entry turn (y := G (run (tick entry turn) t (stateM u0 y0))) hnz K
      dsimp only at hstep
      rw [hst_eta] at hstep
      exact hstep
  have hat := hwalk m (leR m)
  rw [hm_done, app_zero] at hat
  have hfinal : run (tick entry turn) N (stateM u0 y0) = run (tick entry turn) m (stateM u0 y0) := by
    rw [← invSub m N hle, run_add]
    have hidle : at1 (tick entry turn) (run (tick entry turn) m (stateM u0 y0)) =
        run (tick entry turn) m (stateM u0 y0) := by
      conv => lhs; rw [← StockPairRaw.pair_eta (run (tick entry turn) m (stateM u0 y0)), hm_done]
      change at1 (tick entry turn) (stateM Z _) = _
      rw [tick_idle, stateM, ← hm_done, StockPairRaw.pair_eta]
    exact run_idle (tick entry turn) hidle (N ⊖ₚ m)
  exact ⟨hle, by rw [hfinal]; exact hat⟩

/-! ### `Terminates`, `closeVal`, and universal one-step unfolding `clause_unfold_M` -/

def Terminates (entry turn : PR 1) (b : Nat) (h : PR 1) (x : M) : Prop :=
  F (run (tick entry turn) (at1 (period b) (S (at1 h x))) (launchM entry x Z)) = Z

def closeVal (entry turn : PR 1) (b : Nat) (h : PR 1) (x : M) : M :=
  G (run (tick entry turn) (at1 (period b) (S (at1 h x))) (launchM entry x Z))

theorem close_eval {X : Type} {u t v : X → Nat}
    (f : Clause u (StockSponsor.Static.Below u t v) v) (height : Calc u t) (x : M) :
    at1 (close f height).pr x = closeVal f.entry f.turn f.bound height.pr x := by
  unfold at1 close closeVal launchM stateM pushM
  rw [rightE, twoE, iteratePR_eq_run, oneE, incE, pairE, consCodeE, constant_eval, lit_zero]
  rfl

private theorem local_run_steps {entry turn : PR 1} {b : Nat} {h : PR 1}
    {i j y d : M} {r : Nat}
    (e : LocalM turn (fun a ans => at1 h a <ₚ d ∧ Terminates entry turn b h a ∧
        closeVal entry turn b h a = ans) (pairN i j) y r) (K : M) :
    ∃ m : M, m ≤ₚ S (timesM (lit r) (S (at1 (period b) d))) ∧
      run (tick entry turn) m (stateM (pushM i K) j) = stateM K y := by
  generalize hp : pairN i j = s at e
  induction e generalizing i j K with
  | @ret s y n eq =>
    subst hp
    refine ⟨O, ?_, ?_⟩
    · rw [O]; exact leSucc (leZ _)
    · rw [O, runS, runZ]; exact tick_returned entry turn eq K
  | @sub s x k a y n eq hrel _ ih =>
    subst hp
    obtain ⟨hlt, hterm, hval⟩ := hrel
    have hstep1 : at1 (tick entry turn) (stateM (pushM i K) j) =
        stateM (app (consN (at1 entry x) Z) (pushM k K)) Z := by
      rw [app_cons, app_zero]; exact tick_issued entry turn eq K
    have hch := tick_frame_append entry turn hterm (pushM k K)
    let m1 := at2 (firstEmptyPR (tick entry turn))
      (at1 (period b) (S (at1 h x))) (launchM entry x Z)
    have hm1_le : m1 ≤ₚ at1 (period b) (S (at1 h x)) := hch.1
    have hm1_run : run (tick entry turn) m1 (stateM (app (consN (at1 entry x) Z) (pushM k K)) Z) =
        stateM (pushM k K) a := by
      rw [← hval]; exact hch.2
    obtain ⟨m2, hm2_le, hm2_run⟩ := ih K rfl
    refine ⟨S (m1 ⊕ₚ m2), ?_, ?_⟩
    · have hp_le : at1 (period b) (S (at1 h x)) ≤ₚ at1 (period b) d := periodM_mono b hlt
      have hm1_d : m1 ≤ₚ at1 (period b) d := leTrans hm1_le hp_le
      have htot : S (m1 ⊕ₚ m2) ≤ₚ S (at1 (period b) d ⊕ₚ S (timesM (lit n) (S (at1 (period b) d)))) :=
        leSucc (add_le_add_M hm1_d hm2_le)
      rw [lit_succ, timesM_S_left, addSucc]
      rwa [addS] at htot
    · rw [run_step_front, hstep1, run_add, hm1_run, hm2_run]

/-- Universal one-step unfolding theorem for `StockSponsor.Static.close` in any PRA model `M`:
if the local clause on `x` uses at most `b` subcalls, all of strictly smaller `h`-rank
and terminating with their `closeVal` answers, then `x` terminates and `closeVal x = y`. -/
theorem clause_unfold_M {entry turn : PR 1} {b : Nat} {h : PR 1} {x y : M} {r : Nat}
    (hr : r ≤ b)
    (e : LocalM turn (fun a ans => at1 h a <ₚ at1 h x ∧ Terminates entry turn b h a ∧
        closeVal entry turn b h a = ans) (pairN (at1 entry x) Z) y r) :
    Terminates entry turn b h x ∧ closeVal entry turn b h x = y := by
  obtain ⟨m, hm_le, hm_run⟩ := local_run_steps (b := b) (h := h) (d := at1 h x) e Z
  have hle_b : lit r ≤ₚ (lit b : M) := by
    have : r ≤ b := hr
    clear hr e m hm_le hm_run
    induction this with
    | refl => exact leR _
    | step _ ih => rw [lit_succ]; exact leTrans ih (leStep _)
  have hbound : m ≤ₚ at1 (period b) (S (at1 h x)) := by
    rw [periodM_S]
    exact leTrans hm_le (leSucc (timesM_mono_left hle_b _))
  have hfull : run (tick entry turn) (at1 (period b) (S (at1 h x))) (launchM entry x Z) = stateM Z y := by
    rw [← invSub m (at1 (period b) (S (at1 h x))) hbound, run_add]
    change run (tick entry turn) _ (run (tick entry turn) m (stateM (pushM (at1 entry x) Z) Z)) = _
    rw [hm_run]
    exact run_idle (tick entry turn) (tick_idle entry turn y) _
  exact ⟨by unfold Terminates; rw [hfull, stateM, fstPair],
         by unfold closeVal; rw [hfull, stateM, sndPair]⟩

/-! ### Generic quantifier-free forward stack-fuel termination engine -/

/-- Forward QF `Model.induction` on step count `t ≤ T` for any PR stack machine `step : PR 1`.
Given QF PR invariant `inv : PR 2` (`at2 inv cfg st = O`), PR fuel `fuel : PR 1`,
and a proof that every active (`F st ≠ Z`) step preserves `inv` and strictly decreases `fuel`,
concludes that after `T ≥ fuel s0` steps the stack is empty (`F = Z`) and `inv` holds. -/
theorem terminates_by_stack (step : PR 1) (inv : PR 2) (fuel : PR 1)
    {cfg s0 T : M}
    (hinit : at2 inv cfg s0 = O)
    (hfuel0 : at1 fuel s0 ≤ₚ T)
    (hidle : ∀ st : M, F st = Z → at1 step st = st)
    (hstep : ∀ st : M, at2 inv cfg st = O → F st ≠ Z →
      at2 inv cfg (at1 step st) = O ∧ S (at1 fuel (at1 step st)) ≤ₚ at1 fuel st) :
    F (run step T s0) = Z ∧ at2 inv cfg (run step T s0) = O := by
  have hinv : ∀ t : M, t ≤ₚ T →
      at2 inv cfg (run step t s0) = O ∧
      (F (run step t s0) = Z ∨ at1 fuel (run step t s0) ⊕ₚ t ≤ₚ T) := by
    refine Model.induction (fun t => t ≤ₚ T →
        at2 inv cfg (run step t s0) = O ∧
        (F (run step t s0) = Z ∨ at1 fuel (run step t s0) ⊕ₚ t ≤ₚ T))
      (by unfold LEq run; pra_matrix) ?_ ?_
    · intro _; rw [runZ, addZ]; exact ⟨hinit, .inr hfuel0⟩
    · intro t ih hSt
      have ht : t ≤ₚ T := leTrans (leStep t) hSt
      obtain ⟨hok, hdisj⟩ := ih ht
      by_cases hz : F (run step t s0) = Z
      · rw [runS, hidle _ hz]; exact ⟨hok, .inl hz⟩
      · rcases hdisj with hz' | hle
        · exact False.elim (hz hz')
        · obtain ⟨hok', hf'⟩ := hstep _ hok hz
          rw [runS]
          refine ⟨hok', .inr ?_⟩
          have h1 : at1 fuel (at1 step (run step t s0)) ⊕ₚ S t ≤ₚ at1 fuel (run step t s0) ⊕ₚ t := by
            rw [addS, ← addSucc]
            exact add_le_add_M hf' (leR t)
          exact leTrans h1 hle
  obtain ⟨hokT, hdisjT⟩ := hinv T (leR T)
  refine ⟨?_, hokT⟩
  rcases hdisjT with hz | hle
  · exact hz
  · by_cases hz : F (run step T s0) = Z
    · exact hz
    · exfalso
      have hfz : at1 fuel (run step T s0) = Z := le_zero_eq (add_le_right_cancel (by rwa [addZero]))
      have ⟨_, hdec⟩ := hstep _ hokT hz
      rw [hfz] at hdec
      exact lt_not_le hdec (leZ _)

/-! ### Shared arbitrary-PRA-model recursion theorem `close_rec_M` over `Static.close` -/

section CloseRec

private def smAnd {k : Nat} (a b : PR k) : PR k :=
  eqIf a (inc .zero) (eqIf b (inc .zero) (inc .zero) .zero) .zero

private def smEq {k : Nat} (a b : PR k) : PR k :=
  eqIf a b (inc .zero) .zero

private theorem smAndE {k : Nat} (a b : PR k) (v : Fin k → M) :
    eval (smAnd a b) v = if eval a v = O ∧ eval b v = O then O else Z := by
  unfold smAnd
  by_cases ha : eval a v = O
  · rw [eqIfSame _ _ _ _ _ (by rw [incE, Equations.zero]; exact ha)]
    by_cases hb : eval b v = O
    · rw [eqIfSame _ _ _ _ _ (by rw [incE, Equations.zero]; exact hb), ite_eq_left ⟨ha, hb⟩,
        incE, Equations.zero]; rfl
    · rw [eqIfDiff _ _ _ _ _ (by rw [incE, Equations.zero]; exact hb),
        ite_eq_right (fun h => hb h.2), Equations.zero]
  · rw [eqIfDiff _ _ _ _ _ (by rw [incE, Equations.zero]; exact ha),
      ite_eq_right (fun h => ha h.1), Equations.zero]

private theorem smEqE {k : Nat} (a b : PR k) (v : Fin k → M) :
    eval (smEq a b) v = if eval a v = eval b v then O else Z := by
  unfold smEq
  by_cases h : eval a v = eval b v
  · rw [eqIfSame _ _ _ _ _ h, ite_eq_left h, incE, Equations.zero]; rfl
  · rw [eqIfDiff _ _ _ _ _ h, ite_eq_right h, Equations.zero]

/-- Shadow-stack frame: `pairN (pairN x rem) (pairN k (pairN aux expCh))`.
Shadow state: `pairN S (pairN val (pairN fresh childTop))`. -/
def shadowFrameM (x rem k aux expCh : M) : M :=
  pairN (pairN x rem) (pairN k (pairN aux expCh))

def shadowStateM (S val fresh childTop : M) : M :=
  pairN S (pairN val (pairN fresh childTop))

def shadowProjPR : PR 1 :=
  two (foldrPR (inc (pair (one Aperture.Code.first (one Aperture.Code.second (.proj 0))) (.proj 1))))
    (.proj 0) .zero

private theorem shadowProjM_Z : at1 shadowProjPR (Z : M) = Z := by
  unfold at1 shadowProjPR; rw [twoE, Equations.proj, Equations.zero]; exact foldrM_Z _ Z

private theorem shadowProjM_cons (x rem k aux expCh rest : M) :
    at1 shadowProjPR (consN (shadowFrameM x rem k aux expCh) rest) = consN k (at1 shadowProjPR rest) := by
  have h : ∀ w : M, at1 shadowProjPR w =
      foldrM (inc (pair (one Aperture.Code.first (one Aperture.Code.second (.proj 0))) (.proj 1))) w Z := by
    intro w; unfold at1 shadowProjPR; rw [twoE, Equations.proj, Equations.zero]; rfl
  rw [h, foldrM_cons, ← h]
  unfold at2 shadowFrameM
  have hp0 : push (pairN (pairN x rem) (pairN k (pairN aux expCh))) (push (at1 shadowProjPR rest) Fin.elim0) 0 =
      pairN (pairN x rem) (pairN k (pairN aux expCh)) := rfl
  have hp1 : push (pairN (pairN x rem) (pairN k (pairN aux expCh))) (push (at1 shadowProjPR rest) Fin.elim0) 1 =
      at1 shadowProjPR rest := rfl
  rw [incE, pairE, oneE, oneE, Equations.proj, Equations.proj, hp0, hp1, fE, gE, sndPair, fstPair]
  rfl

def shadowStepPR (entry turn : PR 1) (b : Nat) : PR 1 :=
  let st := PR.proj 0
  let S := left st
  let restSt := right st
  let val := left restSt
  let fresh := left (right restSt)
  let fr := hd S
  let tlS := tl S
  let x := left (left fr)
  let rem := right (left fr)
  let k := left (right fr)
  let aux := left (right (right fr))
  let r := one turn (pair k val)
  let rF := left r
  let rG := right r
  let doneSt := pair tlS (pair rG (pair .zero x))
  let xCh := one pred rF
  let aux' := chooseZero fresh (pair val aux) .zero
  let frWait := pair (pair x (one pred rem)) (pair rG (pair aux' xCh))
  let frChild := pair (pair xCh (constant b)) (pair (one entry xCh) (pair .zero .zero))
  let callSt := pair (consCode frChild (consCode frWait tlS)) (pair .zero (pair (inc .zero) .zero))
  chooseZero S st (chooseZero rF doneSt callSt)

private theorem shadowStep_idle (entry turn : PR 1) (b : Nat) (val fresh ch : M) :
    at1 (shadowStepPR entry turn b) (shadowStateM Z val fresh ch) = shadowStateM Z val fresh ch := by
  unfold at1 shadowStepPR shadowStateM
  have hp0 : push (pairN Z (pairN val (pairN fresh ch))) Fin.elim0 0 =
      pairN Z (pairN val (pairN fresh ch)) := rfl
  rw [chooseE, leftE, Equations.proj, hp0, fstPair, condZ]

private theorem shadowStep_done (entry turn : PR 1) (b : Nat)
    {x rem k aux expCh rest val fresh ch y : M}
    (ht : at1 turn (pairN k val) = doneM y) :
    at1 (shadowStepPR entry turn b)
      (shadowStateM (consN (shadowFrameM x rem k aux expCh) rest) val fresh ch) =
      shadowStateM rest y Z x := by
  unfold at1 shadowStepPR shadowStateM shadowFrameM
  let S0 := consN (pairN (pairN x rem) (pairN k (pairN aux expCh))) rest
  let st0 := pairN S0 (pairN val (pairN fresh ch))
  have hp0 : push st0 Fin.elim0 0 = st0 := rfl
  have hS : eval (left (.proj 0)) (push st0 Fin.elim0) = S0 := by
    rw [leftE, Equations.proj, hp0, fstPair]
  have hhd : eval (hd (left (.proj 0))) (push st0 Fin.elim0) =
      pairN (pairN x rem) (pairN k (pairN aux expCh)) := by
    rw [headE, hS, headCons]
  have htl : eval (tl (left (.proj 0))) (push st0 Fin.elim0) = rest := by
    rw [tailE, hS, tailCons]
  have hval : eval (left (right (.proj 0))) (push st0 Fin.elim0) = val := by
    rw [leftE, rightE, Equations.proj, hp0, sndPair, fstPair]
  have hk : eval (left (right (hd (left (.proj 0))))) (push st0 Fin.elim0) = k := by
    rw [leftE, rightE, hhd, sndPair, fstPair]
  have hx : eval (left (left (hd (left (.proj 0))))) (push st0 Fin.elim0) = x := by
    rw [leftE, leftE, hhd, fstPair, fstPair]
  have hr : eval (one turn (pair (left (right (hd (left (.proj 0))))) (left (right (.proj 0)))))
      (push st0 Fin.elim0) = pairN Z y := by
    rw [oneE, pairE, hk, hval]; exact ht
  rw [chooseE, hS]
  change cond (S (pairN _ rest)) _ _ = _
  rw [condS, chooseE, leftE, hr, fstPair, condZ, pairE, htl, pairE, rightE, hr, sndPair,
    pairE, Equations.zero, hx]

private theorem shadowStep_call (entry turn : PR 1) (b : Nat)
    {x rem k aux expCh rest val fresh ch xCh kNext : M}
    (ht : at1 turn (pairN k val) = callM xCh kNext) :
    at1 (shadowStepPR entry turn b)
      (shadowStateM (consN (shadowFrameM x rem k aux expCh) rest) val fresh ch) =
      let aux' := cond fresh (pairN val aux) Z
      shadowStateM
        (consN (shadowFrameM xCh (lit b) (at1 entry xCh) Z Z)
          (consN (shadowFrameM x (Aperture.PRA.P rem) kNext aux' xCh) rest))
        Z O Z := by
  unfold at1 shadowStepPR shadowStateM shadowFrameM
  let S0 := consN (pairN (pairN x rem) (pairN k (pairN aux expCh))) rest
  let st0 := pairN S0 (pairN val (pairN fresh ch))
  have hp0 : push st0 Fin.elim0 0 = st0 := rfl
  have hS : eval (left (.proj 0)) (push st0 Fin.elim0) = S0 := by
    rw [leftE, Equations.proj, hp0, fstPair]
  have hhd : eval (hd (left (.proj 0))) (push st0 Fin.elim0) =
      pairN (pairN x rem) (pairN k (pairN aux expCh)) := by
    rw [headE, hS, headCons]
  have htl : eval (tl (left (.proj 0))) (push st0 Fin.elim0) = rest := by
    rw [tailE, hS, tailCons]
  have hval : eval (left (right (.proj 0))) (push st0 Fin.elim0) = val := by
    rw [leftE, rightE, Equations.proj, hp0, sndPair, fstPair]
  have hfr : eval (left (right (right (.proj 0)))) (push st0 Fin.elim0) = fresh := by
    rw [leftE, rightE, rightE, Equations.proj, hp0, sndPair, sndPair, fstPair]
  have hk : eval (left (right (hd (left (.proj 0))))) (push st0 Fin.elim0) = k := by
    rw [leftE, rightE, hhd, sndPair, fstPair]
  have hx : eval (left (left (hd (left (.proj 0))))) (push st0 Fin.elim0) = x := by
    rw [leftE, leftE, hhd, fstPair, fstPair]
  have hrem : eval (right (left (hd (left (.proj 0))))) (push st0 Fin.elim0) = rem := by
    rw [rightE, leftE, hhd, fstPair, sndPair]
  have haux : eval (left (right (right (hd (left (.proj 0)))))) (push st0 Fin.elim0) = aux := by
    rw [leftE, rightE, rightE, hhd, sndPair, sndPair, fstPair]
  have hr : eval (one turn (pair (left (right (hd (left (.proj 0))))) (left (right (.proj 0)))))
      (push st0 Fin.elim0) = pairN (S xCh) kNext := by
    rw [oneE, pairE, hk, hval]; exact ht
  rw [chooseE, hS]
  change cond (S (pairN _ rest)) _ _ = _
  rw [condS, chooseE, leftE, hr, fstPair, condS]
  rw [pairE, consCodeE, consCodeE, pairE, pairE, pairE, pairE, pairE, pairE, pairE, pairE, pairE, pairE,
    chooseE, pairE, constant_eval, incE, Equations.zero, htl, hval, hfr, hx, haux,
    onePredE, onePredE, hrem, oneE, onePredE, leftE, hr, fstPair, predS, rightE, hr, sndPair]
  rfl

def shadowFrameFuelPR (b : Nat) (h : PR 1) : PR 1 :=
  let fr := PR.proj 0
  let x := left (left fr)
  let rem := right (left fr)
  inc (two StockIndexedUnifiedPRBadTest.times rem (inc (one (period b) (one h x))))

def shadowFuelPR (b : Nat) (h : PR 1) : PR 1 :=
  two (foldrPR (add (one (shadowFrameFuelPR b h) (.proj 0)) (.proj 1))) (left (.proj 0)) .zero

private theorem shadowFuel_Z (b : Nat) (h : PR 1) (val fresh ch : M) :
    at1 (shadowFuelPR b h) (shadowStateM Z val fresh ch) = Z := by
  unfold at1 shadowFuelPR shadowStateM
  have hp0 : push (pairN Z (pairN val (pairN fresh ch))) Fin.elim0 0 =
      pairN Z (pairN val (pairN fresh ch)) := rfl
  rw [twoE, leftE, Equations.proj, hp0, fstPair, Equations.zero]
  exact foldrM_Z _ Z

private theorem shadowFuel_cons (b : Nat) (h : PR 1)
    (x rem k aux expCh rest val fresh ch : M) :
    at1 (shadowFuelPR b h)
      (shadowStateM (consN (shadowFrameM x rem k aux expCh) rest) val fresh ch) =
      S (timesM rem (S (at1 (period b) (at1 h x)))) ⊕ₚ
        at1 (shadowFuelPR b h) (shadowStateM rest Z Z Z) := by
  have hev : ∀ (S v f c : M),
      at1 (shadowFuelPR b h) (shadowStateM S v f c) =
        foldrM (add (one (shadowFrameFuelPR b h) (.proj 0)) (.proj 1)) S Z := by
    intro S v f c; unfold at1 shadowFuelPR shadowStateM
    have hp0 : push (pairN S (pairN v (pairN f c))) Fin.elim0 0 = pairN S (pairN v (pairN f c)) := rfl
    rw [twoE, leftE, Equations.proj, hp0, fstPair, Equations.zero]; rfl
  rw [hev, foldrM_cons, ← hev rest Z Z Z]
  unfold at2
  have hp0 : push (shadowFrameM x rem k aux expCh)
      (push (at1 (shadowFuelPR b h) (shadowStateM rest Z Z Z)) Fin.elim0) 0 =
      shadowFrameM x rem k aux expCh := rfl
  have hp1 : push (shadowFrameM x rem k aux expCh)
      (push (at1 (shadowFuelPR b h) (shadowStateM rest Z Z Z)) Fin.elim0) 1 =
      at1 (shadowFuelPR b h) (shadowStateM rest Z Z Z) := rfl
  rw [addE, oneE, Equations.proj, Equations.proj, hp0, hp1]
  congr 1
  unfold at1 shadowFrameFuelPR shadowFrameM
  have hq0 : push (pairN (pairN x rem) (pairN k (pairN aux expCh))) Fin.elim0 0 =
      pairN (pairN x rem) (pairN k (pairN aux expCh)) := rfl
  rw [incE, twoE, rightE, leftE, incE, oneE, oneE, leftE, leftE, Equations.proj, hq0,
    fstPair, fstPair, sndPair]
  rfl

/-- Right fold validating the waiting stack `rest` below the active top frame.
Given `cfg, x0`, `chainWalkM rest` returns `pairN ok neededTopX`:
- `Z` ↦ `pairN O x0`
- `fr :: tl` ↦ checks `tl.ok = O ∧ fr.x = tl.neededTopX ∧ WaitOk cfg fr fr.expCh = O` and outputs `fr.expCh`. -/
def chainWalkStepPR (WaitOk : PR 3) : PR 2 :=
  let fr := PR.proj 0
  let acc := PR.proj 1
  let cfg := one Aperture.Code.first acc
  let info := one Aperture.Code.second acc
  let okTl := one Aperture.Code.first info
  let needX := one Aperture.Code.second info
  let x := one Aperture.Code.first (one Aperture.Code.first fr)
  let expCh := one Aperture.Code.second (one Aperture.Code.second (one Aperture.Code.second fr))
  let okHere := smAnd okTl (smAnd (smEq x needX) (StockIndexedUnifiedPRTableAt.three WaitOk cfg fr expCh))
  pair cfg (pair okHere expCh)

def chainWalkPR (WaitOk : PR 3) : PR 2 :=
  one Aperture.Code.second
    (two (foldrPR (chainWalkStepPR WaitOk)) (.proj 0)
      (pair (one Aperture.Code.first (.proj 1)) (pair (inc .zero) (one Aperture.Code.second (.proj 1)))))

private theorem chainWalk_fst (WaitOk : PR 3) (cfg x0 rest : M) :
    F (foldrM (chainWalkStepPR WaitOk) rest (pairN cfg (pairN O x0))) = cfg := by
  let f : PR 2 := one Aperture.Code.first
    (two (foldrPR (chainWalkStepPR WaitOk)) (.proj 0)
      (pair (one Aperture.Code.first (.proj 1)) (pair (inc .zero) (one Aperture.Code.second (.proj 1)))))
  let g : PR 2 := one Aperture.Code.first (.proj 1)
  have fe : ∀ l : M, at2 f l (pairN cfg x0) =
      F (foldrM (chainWalkStepPR WaitOk) l (pairN cfg (pairN O x0))) := by
    intro l; unfold at2 f
    have hp0 : push l (push (pairN cfg x0) Fin.elim0) 0 = l := rfl
    have hp1 : push l (push (pairN cfg x0) Fin.elim0) 1 = pairN cfg x0 := rfl
    simp only [oneE, twoE, pairE, incE, Equations.proj, Equations.zero, hp0, hp1, fE, gE, fstPair, sndPair]
    rfl
  have ge : ∀ l : M, at2 g l (pairN cfg x0) = cfg := by
    intro l; unfold at2 g
    have hp1 : push l (push (pairN cfg x0) Fin.elim0) 1 = pairN cfg x0 := rfl
    rw [oneE, Equations.proj, hp1, fE, fstPair]
  have res := list_induction_eq f g (pairN cfg x0)
    (by rw [fe, ge, foldrM_Z, fstPair])
    (fun a w ih => by
      rw [fe, ge] at ih ⊢
      rw [foldrM_cons]
      have hp : foldrM (chainWalkStepPR WaitOk) w (pairN cfg (pairN O x0)) =
          pairN cfg (G (foldrM (chainWalkStepPR WaitOk) w (pairN cfg (pairN O x0)))) := by
        conv => lhs; rw [← StockPairRaw.pair_eta (foldrM (chainWalkStepPR WaitOk) w (pairN cfg (pairN O x0)))]
        rw [ih]
      rw [hp]
      generalize G (foldrM (chainWalkStepPR WaitOk) w (pairN cfg (pairN O x0))) = v
      unfold at2 chainWalkStepPR
      have hp1 : push a (push (pairN cfg v) Fin.elim0) 1 = pairN cfg v := rfl
      rw [pairE, oneE, Equations.proj, hp1, fE, fstPair, fstPair]) rest
  rwa [fe, ge] at res

private theorem chainWalk_eq (WaitOk : PR 3) (rest cfg x0 : M) :
    at2 (chainWalkPR WaitOk) rest (pairN cfg x0) =
      G (foldrM (chainWalkStepPR WaitOk) rest (pairN cfg (pairN O x0))) := by
  unfold at2 chainWalkPR
  have hp0 : push rest (push (pairN cfg x0) Fin.elim0) 0 = rest := rfl
  have hp1 : push rest (push (pairN cfg x0) Fin.elim0) 1 = pairN cfg x0 := rfl
  simp only [oneE, twoE, pairE, incE, Equations.proj, Equations.zero, hp0, hp1, fE, gE, fstPair, sndPair]
  rfl

private theorem chainWalk_Z (WaitOk : PR 3) (cfg x0 : M) :
    at2 (chainWalkPR WaitOk) Z (pairN cfg x0) = pairN O x0 := by
  rw [chainWalk_eq, foldrM_Z, sndPair]

private theorem chainWalk_cons (WaitOk : PR 3) (x rem k aux expCh rest cfg x0 : M) :
    let prev := at2 (chainWalkPR WaitOk) rest (pairN cfg x0)
    at2 (chainWalkPR WaitOk) (consN (shadowFrameM x rem k aux expCh) rest) (pairN cfg x0) =
      pairN
        (if F prev = O ∧ (if (if x = G prev then (O : M) else Z) = O ∧
            at3 WaitOk cfg (shadowFrameM x rem k aux expCh) expCh = O then (O : M) else Z) = O
          then O else Z)
        expCh := by
  intro prev
  rw [chainWalk_eq, foldrM_cons]
  have hp : foldrM (chainWalkStepPR WaitOk) rest (pairN cfg (pairN O x0)) = pairN cfg prev := by
    conv => lhs; rw [← StockPairRaw.pair_eta (foldrM (chainWalkStepPR WaitOk) rest (pairN cfg (pairN O x0)))]
    rw [chainWalk_fst, ← chainWalk_eq]
  rw [hp]
  unfold at2 chainWalkStepPR shadowFrameM
  have hp0 : push (pairN (pairN x rem) (pairN k (pairN aux expCh))) (push (pairN cfg prev) Fin.elim0) 0 =
      pairN (pairN x rem) (pairN k (pairN aux expCh)) := rfl
  have hp1 : push (pairN (pairN x rem) (pairN k (pairN aux expCh))) (push (pairN cfg prev) Fin.elim0) 1 =
      pairN cfg prev := rfl
  simp only [pairE, smAndE, smEqE, threeE, oneE, Equations.proj, hp0, hp1, fE, gE, fstPair, sndPair]

def shadowInvPR (entry : PR 1) (b : Nat) (Pre : PR 2) (Post WaitOk : PR 3) : PR 2 :=
  let param := PR.proj 0
  let cfg := one Aperture.Code.first param
  let x0 := one Aperture.Code.second param
  let st := PR.proj 1
  let S := one Aperture.Code.first st
  let restSt := one Aperture.Code.second st
  let val := one Aperture.Code.first restSt
  let fresh := one Aperture.Code.first (one Aperture.Code.second restSt)
  let childTop := one Aperture.Code.second (one Aperture.Code.second restSt)
  let fr := hd S
  let tlS := tl S
  let x := one Aperture.Code.first (one Aperture.Code.first fr)
  let rem := one Aperture.Code.second (one Aperture.Code.first fr)
  let k := one Aperture.Code.first (one Aperture.Code.second fr)
  let aux := one Aperture.Code.first (one Aperture.Code.second (one Aperture.Code.second fr))
  let ch := two (chainWalkPR WaitOk) tlS param
  let doneInv := smAnd (smEq fresh .zero)
    (smAnd (smEq childTop x0) (StockIndexedUnifiedPRTableAt.three Post cfg x0 val))
  let freshInv := smAnd (two Pre cfg x)
    (smAnd (smEq rem (constant b))
      (smAnd (smEq k (one entry x))
        (smAnd (smEq aux .zero) (smEq val .zero))))
  let resumeInv := smAnd (StockIndexedUnifiedPRTableAt.three WaitOk cfg fr childTop)
    (StockIndexedUnifiedPRTableAt.three Post cfg childTop val)
  let activeInv := smAnd (one Aperture.Code.first ch)
    (smAnd (smEq x (one Aperture.Code.second ch))
      (chooseZero fresh resumeInv freshInv))
  chooseZero S doneInv activeInv

private theorem sm_ite_iff {P : Prop} [Decidable P] :
    ((if P then (O : M) else Z) = O) ↔ P := by
  by_cases h : P
  · rw [ite_eq_left h]; exact ⟨fun _ => h, fun _ => rfl⟩
  · rw [ite_eq_right h]; exact ⟨fun e => False.elim (zeroNeOne e), fun hp => False.elim (h hp)⟩

private theorem shadowInv_Z (entry : PR 1) (b : Nat) (Pre : PR 2) (Post WaitOk : PR 3)
    (cfg x0 val fresh ch : M) :
    at2 (shadowInvPR entry b Pre Post WaitOk) (pairN cfg x0) (shadowStateM Z val fresh ch) = O ↔
      fresh = Z ∧ ch = x0 ∧ at3 Post cfg x0 val = O := by
  unfold at2 shadowInvPR shadowStateM
  have hp0 : push (pairN cfg x0) (push (pairN Z (pairN val (pairN fresh ch))) Fin.elim0) 0 =
      pairN cfg x0 := rfl
  have hp1 : push (pairN cfg x0) (push (pairN Z (pairN val (pairN fresh ch))) Fin.elim0) 1 =
      pairN Z (pairN val (pairN fresh ch)) := rfl
  rw [chooseE, oneE, Equations.proj, hp1, fE, fstPair, condZ]
  simp only [smAndE, smEqE, threeE, oneE, Equations.proj, Equations.zero, hp0, hp1, fE, gE,
    fstPair, sndPair, sm_ite_iff]

private theorem shadowInv_cons (entry : PR 1) (b : Nat) (Pre : PR 2) (Post WaitOk : PR 3)
    (cfg x0 x rem k aux expCh rest val fresh ch : M) :
    at2 (shadowInvPR entry b Pre Post WaitOk) (pairN cfg x0)
        (shadowStateM (consN (shadowFrameM x rem k aux expCh) rest) val fresh ch) = O ↔
      (F (at2 (chainWalkPR WaitOk) rest (pairN cfg x0)) = O ∧
       x = G (at2 (chainWalkPR WaitOk) rest (pairN cfg x0)) ∧
       ((fresh = Z ∧
          at3 WaitOk cfg (shadowFrameM x rem k aux expCh) ch = O ∧ at3 Post cfg ch val = O) ∨
        (fresh ≠ Z ∧
          at2 Pre cfg x = O ∧ rem = lit b ∧ k = at1 entry x ∧ aux = Z ∧ val = Z))) := by
  unfold at2 shadowInvPR shadowStateM shadowFrameM
  let fr := pairN (pairN x rem) (pairN k (pairN aux expCh))
  let st := pairN (consN fr rest) (pairN val (pairN fresh ch))
  have hp0 : push (pairN cfg x0) (push st Fin.elim0) 0 = pairN cfg x0 := rfl
  have hp1 : push (pairN cfg x0) (push st Fin.elim0) 1 = st := rfl
  have hhd : eval (hd (one Aperture.Code.first (.proj 1))) (push (pairN cfg x0) (push st Fin.elim0)) = fr := by
    rw [headE, oneE, Equations.proj, hp1, fE, fstPair, headCons]
  have htl : eval (tl (one Aperture.Code.first (.proj 1))) (push (pairN cfg x0) (push st Fin.elim0)) = rest := by
    rw [tailE, oneE, Equations.proj, hp1, fE, fstPair, tailCons]
  rw [chooseE, oneE, Equations.proj, hp1, fE, fstPair]
  change cond (S (pairN fr rest)) _ _ = O ↔ _
  rw [condS]
  simp only [smAndE, smEqE, chooseE, threeE, twoE, hhd, htl, oneE, constant_eval,
    Equations.proj, Equations.zero, hp0, hp1, fr, st, fE, gE, fstPair, sndPair, sm_ite_iff]
  constructor
  · rintro ⟨hc1, hc2, hbr⟩
    refine ⟨hc1, hc2, ?_⟩
    by_cases hf : fresh = Z
    · rw [hf, condZ, sm_ite_iff] at hbr; exact .inl ⟨hf, hbr.1, hbr.2⟩
    · rw [condNZ hf] at hbr
      simp only [sm_ite_iff] at hbr
      exact .inr ⟨hf, hbr.1, hbr.2.1, hbr.2.2.1, hbr.2.2.2.1, hbr.2.2.2.2⟩
  · rintro ⟨hc1, hc2, ⟨hf, hw, hp⟩ | ⟨hf, hpre, hrem, hk, haux, hval⟩⟩
    · refine ⟨hc1, hc2, ?_⟩; rw [hf, condZ, sm_ite_iff]; exact ⟨hw, hp⟩
    · refine ⟨hc1, hc2, ?_⟩
      rw [condNZ hf]
      simp only [sm_ite_iff]
      exact ⟨hpre, hrem, hk, haux, hval⟩

/-- **Shared arbitrary-PRA-model recursion theorem over `StockSponsor.Static.close`.**
Proves both termination (`Terminates`) and any coded QF postcondition `Post : PR 3`
for a `Static.close` machine `(entry, turn, b, h)` even when auxiliary environments
(`C`, `scope`, frames) grow arbitrarily across recursive calls, requiring only:
- a PR precondition `Pre : PR 2` (`at2 Pre cfg x = O`),
- a PR waiting-frame invariant `WaitOk : PR 3`,
- local launch/resume equations with strictly smaller rank `at1 h x_child <ₚ at1 h x`.

Uses strictly quantifier-free `Model.induction` (`terminates_by_stack`) with exact
stack-sum budget `period b (S (h x0))`. -/
theorem close_rec_M (entry turn : PR 1) (b : Nat) (h : PR 1)
    (Pre : PR 2) (Post WaitOk : PR 3) (cfg : M)
    (hLaunch : ∀ x : M, at2 Pre cfg x = O →
      (∃ y : M, at1 turn (pairN (at1 entry x) Z) = doneM y ∧ at3 Post cfg x y = O) ∨
      (b > 0 ∧ ∃ x1 k1 : M, at1 turn (pairN (at1 entry x) Z) = callM x1 k1 ∧
        at1 h x1 <ₚ at1 h x ∧ at2 Pre cfg x1 = O ∧
        at3 WaitOk cfg (shadowFrameM x (lit (b - 1)) k1 Z x1) x1 = O))
    (hResume : ∀ x rem k aux expCh xCh y : M,
      at3 WaitOk cfg (shadowFrameM x rem k aux expCh) xCh = O →
      at3 Post cfg xCh y = O →
      (∃ y' : M, at1 turn (pairN k y) = doneM y' ∧ at3 Post cfg x y' = O) ∨
      (rem ≠ Z ∧ ∃ x2 k2 : M, at1 turn (pairN k y) = callM x2 k2 ∧
        at1 h x2 <ₚ at1 h x ∧ at2 Pre cfg x2 = O ∧
        at3 WaitOk cfg (shadowFrameM x (Aperture.PRA.P rem) k2 (pairN y aux) x2) x2 = O))
    (x0 : M) (hx0 : at2 Pre cfg x0 = O) :
    Terminates entry turn b h x0 ∧ at3 Post cfg x0 (closeVal entry turn b h x0) = O := by
  let step := shadowStepPR entry turn b
  let inv := shadowInvPR entry b Pre Post WaitOk
  let fuel := shadowFuelPR b h
  let s0 := shadowStateM (consN (shadowFrameM x0 (lit b) (at1 entry x0) Z Z) Z) Z O Z
  let T := at1 (period b) (S (at1 h x0))
  have hinit : at2 inv (pairN cfg x0) s0 = O := by
    rw [shadowInv_cons, chainWalk_Z, fstPair, sndPair]
    exact ⟨rfl, rfl, .inr ⟨oneNeZero, hx0, rfl, rfl, rfl, rfl⟩⟩
  have hfuel0 : at1 fuel s0 ≤ₚ T := by
    show at1 (shadowFuelPR b h) s0 ≤ₚ at1 (period b) (S (at1 h x0))
    rw [shadowFuel_cons, shadowFuel_Z, addZ, periodM_S]
    exact leR _
  have hidle : ∀ st : M, F st = Z → at1 step st = st := fun st hz => by
    have hst : st = shadowStateM Z (F (G st)) (F (G (G st))) (G (G (G st))) := by
      unfold shadowStateM
      rw [StockPairRaw.pair_eta, StockPairRaw.pair_eta, ← hz, StockPairRaw.pair_eta]
    rw [hst]; exact shadowStep_idle entry turn b _ _ _
  have hstep : ∀ st : M, at2 inv (pairN cfg x0) st = O → F st ≠ Z →
      at2 inv (pairN cfg x0) (at1 step st) = O ∧ S (at1 fuel (at1 step st)) ≤ₚ at1 fuel st := by
    intro st hok hnz
    let Scur := F st
    let val := F (G st)
    let fresh := F (G (G st))
    let ch := G (G (G st))
    let fr := Aperture.PRA.head Scur
    let rest := Aperture.PRA.tail Scur
    let x := F (F fr); let rem := G (F fr); let k := F (G fr)
    let aux := F (G (G fr)); let expCh := G (G (G fr))
    have hfr : fr = shadowFrameM x rem k aux expCh := by
      unfold shadowFrameM; simp only [x, rem, k, aux, expCh, StockPairRaw.pair_eta]
    have hst : st = shadowStateM (consN (shadowFrameM x rem k aux expCh) rest) val fresh ch := by
      unfold shadowStateM
      rw [← hfr, cons_eta Scur hnz]
      simp only [Scur, val, fresh, ch, StockPairRaw.pair_eta]
    rw [hst] at hok ⊢
    obtain ⟨hc1, hc2, hbr⟩ := (shadowInv_cons entry b Pre Post WaitOk _ _ _ _ _ _ _ _ _ _ _).mp hok
    have hcall_fuel : ∀ (rem' xCh kNext aux' : M), rem = S rem' → at1 h xCh <ₚ at1 h x →
        S (at1 fuel (shadowStateM
            (consN (shadowFrameM xCh (lit b) (at1 entry xCh) Z Z)
              (consN (shadowFrameM x rem' kNext aux' xCh) rest)) Z O Z)) ≤ₚ
          at1 fuel (shadowStateM (consN (shadowFrameM x rem k aux expCh) rest) val fresh ch) := by
      intro rem' xCh kNext aux' hrem hlt
      show S (at1 (shadowFuelPR b h) _) ≤ₚ at1 (shadowFuelPR b h) _
      rw [shadowFuel_cons, shadowFuel_cons, shadowFuel_cons, hrem, ← periodM_S, timesM_S_left]
      have hmono : at1 (period b) (S (at1 h xCh)) ≤ₚ at1 (period b) (at1 h x) := periodM_mono b hlt
      have h1 : S (at1 (period b) (S (at1 h xCh)) ⊕ₚ
          (S (timesM rem' (S (at1 (period b) (at1 h x)))) ⊕ₚ at1 (shadowFuelPR b h) (shadowStateM rest Z Z Z))) ≤ₚ
          S (at1 (period b) (at1 h x) ⊕ₚ
          (S (timesM rem' (S (at1 (period b) (at1 h x)))) ⊕ₚ at1 (shadowFuelPR b h) (shadowStateM rest Z Z Z))) :=
        leSucc (add_le_add_M hmono (leR _))
      have heq : S (at1 (period b) (at1 h x) ⊕ₚ
          (S (timesM rem' (S (at1 (period b) (at1 h x)))) ⊕ₚ at1 (shadowFuelPR b h) (shadowStateM rest Z Z Z))) =
          S (S (at1 (period b) (at1 h x)) ⊕ₚ timesM rem' (S (at1 (period b) (at1 h x)))) ⊕ₚ
            at1 (shadowFuelPR b h) (shadowStateM rest Z Z Z) := by
        rw [addSucc, addS, ← addAssoc, addSucc, addSucc, addSucc]
      rwa [heq] at h1
    have hdone_inv : ∀ (y : M), at3 Post cfg x y = O →
        at2 inv (pairN cfg x0) (shadowStateM rest y Z x) = O := by
      intro y hy
      by_cases hrz : rest = Z
      · rw [hrz, shadowInv_Z]
        rw [hrz, chainWalk_Z, sndPair] at hc2
        exact ⟨rfl, hc2, hc2 ▸ hy⟩
      · let fr' := Aperture.PRA.head rest
        let tl' := Aperture.PRA.tail rest
        let x' := F (F fr'); let rem' := G (F fr'); let k' := F (G fr')
        let aux' := F (G (G fr')); let expCh' := G (G (G fr'))
        have hfr' : fr' = shadowFrameM x' rem' k' aux' expCh' := by
          unfold shadowFrameM; simp only [x', rem', k', aux', expCh', StockPairRaw.pair_eta]
        have hrest : rest = consN (shadowFrameM x' rem' k' aux' expCh') tl' := by
          rw [← hfr', cons_eta rest hrz]
        rw [hrest, chainWalk_cons] at hc1 hc2
        rw [fstPair] at hc1; rw [sndPair] at hc2
        have hite : ∀ {P : Prop} [Decidable P], ((if P then (O : M) else Z) = O) → P := by
          intro P _ h; by_cases hp : P
          · exact hp
          · rw [ite_eq_right hp] at h; exact False.elim (zeroNeOne h)
        obtain ⟨htl1, hrest1⟩ := hite hc1
        obtain ⟨htl2, hw'⟩ := hite hrest1
        have htx : x' = G (at2 (chainWalkPR WaitOk) tl' (pairN cfg x0)) := hite htl2
        rw [hrest, shadowInv_cons]
        exact ⟨htl1, htx, .inl ⟨rfl, hc2 ▸ hw', hy⟩⟩
    have hfuel_tail : ∀ (S1 v1 f1 c1 v2 f2 c2 : M),
        at1 (shadowFuelPR b h) (shadowStateM S1 v1 f1 c1) =
          at1 (shadowFuelPR b h) (shadowStateM S1 v2 f2 c2) := by
      intro S1 v1 f1 c1 v2 f2 c2
      unfold at1 shadowFuelPR shadowStateM
      have ha : push (pairN S1 (pairN v1 (pairN f1 c1))) Fin.elim0 0 = pairN S1 (pairN v1 (pairN f1 c1)) := rfl
      have hb : push (pairN S1 (pairN v2 (pairN f2 c2))) Fin.elim0 0 = pairN S1 (pairN v2 (pairN f2 c2)) := rfl
      rw [twoE, twoE, leftE, leftE, Equations.proj, Equations.proj, ha, hb, fstPair, fstPair,
        Equations.zero, Equations.zero]
    rcases hbr with ⟨hfZ, hwait, hpost⟩ | ⟨hfNZ, hpre, hremB, hkE, hauxZ, hvalZ⟩
    · -- Resume case
      rcases hResume x rem k aux expCh ch val hwait hpost with
        ⟨y', htd, hpy'⟩ | ⟨hremNZ, x2, k2, htc, hlt, hpre2, hw2⟩
      · rw [shadowStep_done entry turn b htd]
        refine ⟨hdone_inv y' hpy', ?_⟩
        show S (at1 (shadowFuelPR b h) (shadowStateM rest y' Z x)) ≤ₚ
          at1 (shadowFuelPR b h) (shadowStateM (consN (shadowFrameM x rem k aux expCh) rest) val fresh ch)
        rw [shadowFuel_cons, hfuel_tail rest y' Z x Z Z Z, addSucc]
        exact leSucc (leParts' _ _)
      · rw [hfZ] at hcall_fuel ⊢
        rw [shadowStep_call entry turn b htc, condZ]
        refine ⟨?_, hcall_fuel (Aperture.PRA.P rem) x2 k2 (pairN val aux) (pos hremNZ).symm hlt⟩
        rw [shadowInv_cons, chainWalk_cons, fstPair, sndPair]
        have hite_mpr : ∀ {P : Prop} [Decidable P], P → (if P then (O : M) else Z) = O :=
          fun h => ite_eq_left h
        refine ⟨hite_mpr ⟨hc1, hite_mpr ⟨hite_mpr hc2, hw2⟩⟩, rfl,
          .inr ⟨oneNeZero, hpre2, rfl, rfl, rfl, rfl⟩⟩
    · -- Launch case
      rw [hremB, hkE, hauxZ, hvalZ] at hcall_fuel ⊢
      rcases hLaunch x hpre with
        ⟨y, htd, hpy⟩ | ⟨hbpos, x1, k1, htc, hlt, hpre1, hw1⟩
      · rw [shadowStep_done entry turn b htd]
        refine ⟨hdone_inv y hpy, ?_⟩
        show S (at1 (shadowFuelPR b h) (shadowStateM rest y Z x)) ≤ₚ
          at1 (shadowFuelPR b h) (shadowStateM (consN (shadowFrameM x (lit b) (at1 entry x) Z expCh) rest) Z fresh ch)
        rw [shadowFuel_cons, hfuel_tail rest y Z x Z Z Z, addSucc]
        exact leSucc (leParts' _ _)
      · rw [shadowStep_call entry turn b htc, condNZ hfNZ]
        have hbS : (lit b : M) = S (lit (b - 1)) := by
          cases b with
          | zero => omega
          | succ b' => rw [lit_succ]; rfl
        have hpb : Aperture.PRA.P (lit b : M) = lit (b - 1) := by rw [hbS, predS]
        rw [hpb]
        refine ⟨?_, hcall_fuel (lit (b - 1)) x1 k1 Z hbS hlt⟩
        rw [shadowInv_cons, chainWalk_cons, fstPair, sndPair]
        have hite_mpr : ∀ {P : Prop} [Decidable P], P → (if P then (O : M) else Z) = O :=
          fun h => ite_eq_left h
        refine ⟨hite_mpr ⟨hc1, hite_mpr ⟨hite_mpr hc2, hw1⟩⟩, rfl,
          .inr ⟨oneNeZero, hpre1, rfl, rfl, rfl, rfl⟩⟩
  obtain ⟨hdoneT, hinvT⟩ := terminates_by_stack step inv fuel hinit hfuel0 hidle hstep
  -- Lockstep projection of `run step t s0` onto `run (tick entry turn) t (launchM entry x0 Z)`
  have hproj : ∀ t : M,
      stateM (at1 shadowProjPR (F (run step t s0))) (F (G (run step t s0))) =
        run (tick entry turn) t (launchM entry x0 Z) := by
    refine Model.induction (fun t =>
        stateM (at1 shadowProjPR (F (run step t s0))) (F (G (run step t s0))) =
          run (tick entry turn) t (launchM entry x0 Z))
      (by unfold stateM run launchM pushM s0 shadowStateM shadowFrameM; pra_matrix) ?_ ?_
    · rw [runZ, runZ]
      simp only [s0, shadowStateM, fstPair, sndPair, shadowProjM_cons, shadowProjM_Z]
      rfl
    · intro t ih
      rw [runS, runS, ← ih]
      let st := run step t s0
      by_cases hsz : F st = Z
      · have hst : st = shadowStateM Z (F (G st)) (F (G (G st))) (G (G (G st))) := by
          unfold shadowStateM
          rw [StockPairRaw.pair_eta, StockPairRaw.pair_eta, ← hsz, StockPairRaw.pair_eta]
        change stateM (at1 shadowProjPR (F (at1 step st))) (F (G (at1 step st))) =
          at1 (tick entry turn) (stateM (at1 shadowProjPR (F st)) (F (G st)))
        rw [hst, shadowStep_idle, shadowStateM, fstPair, sndPair, fstPair, shadowProjM_Z, tick_idle]
      · let fr := Aperture.PRA.head (F st)
        let rest := Aperture.PRA.tail (F st)
        let x := F (F fr); let rem := G (F fr); let k := F (G fr)
        let aux := F (G (G fr)); let expCh := G (G (G fr))
        let val := F (G st); let fresh := F (G (G st)); let ch := G (G (G st))
        have hfr : fr = shadowFrameM x rem k aux expCh := by
          unfold shadowFrameM; simp only [x, rem, k, aux, expCh, StockPairRaw.pair_eta]
        have hst : st = shadowStateM (consN (shadowFrameM x rem k aux expCh) rest) val fresh ch := by
          unfold shadowStateM
          rw [← hfr, cons_eta (F st) hsz]
          simp only [val, fresh, ch, StockPairRaw.pair_eta]
        change stateM (at1 shadowProjPR (F (at1 step st))) (F (G (at1 step st))) =
          at1 (tick entry turn) (stateM (at1 shadowProjPR (F st)) (F (G st)))
        rw [hst]
        by_cases hret : F (at1 turn (pairN k val)) = Z
        · have htd : at1 turn (pairN k val) = doneM (G (at1 turn (pairN k val))) := by
            unfold doneM; rw [← hret, StockPairRaw.pair_eta]
          rw [shadowStep_done entry turn b htd, shadowStateM, shadowStateM, fstPair, fstPair,
            sndPair, sndPair, fstPair, fstPair, shadowProjM_cons]
          exact (tick_returned entry turn htd _).symm
        · have htc : at1 turn (pairN k val) =
              callM (Aperture.PRA.P (F (at1 turn (pairN k val)))) (G (at1 turn (pairN k val))) := by
            unfold callM; rw [pos hret, StockPairRaw.pair_eta]
          rw [shadowStep_call entry turn b htc, shadowStateM, shadowStateM, fstPair, fstPair,
            sndPair, sndPair, fstPair, fstPair, shadowProjM_cons, shadowProjM_cons, shadowProjM_cons]
          exact (tick_issued entry turn htc _).symm
  have hprojT := hproj T
  have hstT : run step T s0 = shadowStateM Z (F (G (run step T s0)))
      (F (G (G (run step T s0)))) (G (G (G (run step T s0)))) := by
    unfold shadowStateM
    rw [StockPairRaw.pair_eta, StockPairRaw.pair_eta, ← hdoneT, StockPairRaw.pair_eta]
  rw [hstT] at hinvT
  obtain ⟨_, _, hpostT⟩ := (shadowInv_Z entry b Pre Post WaitOk _ _ _ _ _).mp hinvT
  rw [hdoneT, shadowProjM_Z] at hprojT
  refine ⟨?_, ?_⟩
  · unfold Terminates; rw [← hprojT, stateM, fstPair]
  · unfold closeVal; rw [← hprojT, stateM, sndPair]; exact hpostT

end CloseRec

#print axioms tick_frame_append
#print axioms clause_unfold_M
#print axioms terminates_by_stack
#print axioms close_rec_M
#print axioms catM_eq_app
#print axioms mapVec_cons
#print axioms dispatch_hit_M
#print axioms left_join_M

end StockSponsor.PRA
