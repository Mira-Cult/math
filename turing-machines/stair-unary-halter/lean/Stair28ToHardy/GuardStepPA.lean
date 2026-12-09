import PAKit.Code
import Stair28ToHardy.Radix7Tape

/-!
# `PAKit.ND` Transition & Reachability Combinators for `SeededUnaryEntry.guard`

Bridges the 29 closed universal arm theorems of `Stair28ToHardy.Radix7Tape` into
`PAKit.ND.Prov` with:
- `AtRow t q l r` (`t ≤ T ∧ row t ⟨q, l, r⟩`) and `AtRowL t q l r` (radix-7 `LAt`,
  handling blank and non-blank left tape uniformly via Euclidean division by 7).
- `ReachW` / `ReachS` (weak `t ≤ t'` and strict `t < t'` trace reachability) with
  1-line transitivity combinators.
- Single-step rules `stepR`, `stepR_blank`, `stepL_atL`, `stepL_rblank_atL` covering
  all 29 non-halting arms without any `Int` head positions or tick polynomials.

Variable hygiene convention:
- Caller terms avoid `{11, 30, 31, 32, 33, 35, 36}` (e.g., trace inputs `0..7` and
  local variables `40..799`).
- Internal binders: `row` uses `11`; `AtRowL` uses `35, 36`; `ReachW`/`ReachS` use caller's `tVar`
  (default `37`).
-/
namespace Stair28ToHardy.GuardStepPA

open BeeperPA.Spec.PA BeeperPA.PAControls
open PAKit.ND PAKit.Code
open Stair28ToHardy.Radix7Tape
set_option autoImplicit false

/-! ## 1. Variable-Avoidance & `row` / `AtRow` / `AtRowL` Definitions -/

/-- Term avoids all internal binders/staging vars `{11, 30, 31, 32, 33, 35, 36, 37}` of `GuardStepPA`. -/
def CleanTerm (t : Term) : Prop :=
  11 ∉ t.vars ∧ 30 ∉ t.vars ∧ 31 ∉ t.vars ∧ 32 ∉ t.vars ∧
  33 ∉ t.vars ∧ 35 ∉ t.vars ∧ 36 ∉ t.vars ∧ 37 ∉ t.vars

theorem clean_zero : CleanTerm .zero := by simp [CleanTerm, Term.vars]
theorem clean_num (n : Nat) : CleanTerm (.num n) := by
  simp [CleanTerm, term_vars_num]
theorem clean_var {v : Nat} (h11 : v ≠ 11) (h30 : v ≠ 30) (h31 : v ≠ 31) (h32 : v ≠ 32)
    (h33 : v ≠ 33) (h35 : v ≠ 35) (h36 : v ≠ 36) (h37 : v ≠ 37) : CleanTerm (.var v) := by
  simp [CleanTerm, Term.vars, Ne.symm h11, Ne.symm h30, Ne.symm h31, Ne.symm h32,
        Ne.symm h33, Ne.symm h35, Ne.symm h36, Ne.symm h37]
theorem clean_var_low {v : Nat} (hv : v < 11) : CleanTerm (.var v) :=
  clean_var (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
theorem clean_var_hi {v : Nat} (hv : 40 ≤ v) : CleanTerm (.var v) :=
  clean_var (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
theorem clean_succ {t : Term} (ht : CleanTerm t) : CleanTerm (.succ t) := ht
theorem clean_add {a b : Term} (ha : CleanTerm a) (hb : CleanTerm b) : CleanTerm (.add a b) := by
  simp only [CleanTerm, Term.vars, List.mem_append, not_or] at *
  exact ⟨⟨ha.1, hb.1⟩, ⟨ha.2.1, hb.2.1⟩, ⟨ha.2.2.1, hb.2.2.1⟩, ⟨ha.2.2.2.1, hb.2.2.2.1⟩,
         ⟨ha.2.2.2.2.1, hb.2.2.2.2.1⟩, ⟨ha.2.2.2.2.2.1, hb.2.2.2.2.2.1⟩,
         ⟨ha.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.1⟩, ⟨ha.2.2.2.2.2.2.2, hb.2.2.2.2.2.2.2⟩⟩
theorem clean_mul {a b : Term} (ha : CleanTerm a) (hb : CleanTerm b) : CleanTerm (.mul a b) :=
  clean_add ha hb
theorem clean_push7 (d : Nat) {t : Term} (ht : CleanTerm t) : CleanTerm (push7 d t) :=
  clean_add (clean_num d) (clean_mul (clean_num 7) ht)
theorem clean_push7T {d t : Term} (hd : CleanTerm d) (ht : CleanTerm t) : CleanTerm (push7T d t) :=
  clean_add hd (clean_mul (clean_num 7) ht)

/-- Physical row `⟨q, l, r⟩` at time `t ≤ T` (`T = var 1`). -/
def AtRow (t q l r : Term) : Form :=
  .and (.le t (.var 1)) (row t ⟨q, l, r⟩)

/-- Radix-7 `LAt`: left-head configuration where `l = d + 7 * lTail` (`d < 7`) sits under the head
    in `AtRow t q lTail (d + 7 * r)`. Unifies blank (`l = 0 = 0 + 7*0`) and non-blank left tapes! -/
def AtRowL (t q l r : Term) : Form :=
  .ex 35 (.ex 36
    (.and (.lt (.var 35) radix)
      (.and (.eq l (push7T (.var 35) (.var 36)))
            (AtRow t q (.var 36) (push7T (.var 35) r)))))

/-- Tape mode: `false` = standard `AtRow` (head at right), `true` = `AtRowL` (head at left). -/
def AtMode (isL : Bool) (t q l r : Term) : Form :=
  if isL then AtRowL t q l r else AtRow t q l r

/-- Time relation: `false` = `t ≤ t'`, `true` = `t < t'`. -/
def TimeRel (strict : Bool) (t t' : Term) : Form :=
  if strict then .lt t t' else .le t t'

/-- Unified trace reachability: `∃ 37, TimeRel strict t v37 ∧ AtMode isL v37 q' l' r'`. -/
def Reach (strict isL : Bool) (t q' l' r' : Term) : Form :=
  .ex 37 (.and (TimeRel strict t (.var 37)) (AtMode isL (.var 37) q' l' r'))

/-- Weak reachability: `∃ v37, t ≤ v37 ∧ AtRow v37 q' l' r'`. -/
abbrev ReachW (t q' l' r' : Term) : Form := Reach false false t q' l' r'

/-- Strict reachability: `∃ v37, t < v37 ∧ AtRow v37 q' l' r'`. -/
abbrev ReachS (t q' l' r' : Term) : Form := Reach true false t q' l' r'

/-- Weak reachability to an `LAt` configuration: `∃ v37, t ≤ v37 ∧ AtRowL v37 q' l' r'`. -/
abbrev ReachWL (t q' l' r' : Term) : Form := Reach false true t q' l' r'

/-- Strict reachability to an `LAt` configuration: `∃ v37, t < v37 ∧ AtRowL v37 q' l' r'`. -/
abbrev ReachSL (t q' l' r' : Term) : Form := Reach true true t q' l' r'

theorem guardTrace_not_free {u : Nat} (hu : 8 ≤ u) : u ∉ guardTrace.freeVars := by
  have hall : guardTrace.freeVars.all (fun v => decide (v < 8)) = true := by decide
  intro hm
  have hlt : u < 8 := of_decide_eq_true (List.all_eq_true.mp hall u hm)
  omega

theorem initExtracted_not_free {u : Nat} (hu : 8 ≤ u) : u ∉ initExtracted.freeVars := by
  have hall : initExtracted.freeVars.all (fun v => decide (v < 8)) = true := by decide
  intro hm
  have hlt : u < 8 := of_decide_eq_true (List.all_eq_true.mp hall u hm)
  omega

/-! ## 2. `SafeSubst`, `subst`, `freeVars`, and Congruence for `AtRow` & `AtRowL` -/

theorem safeSubst_atRow (x : Nat) (s t q l r : Term) (h11 : 11 ∉ s.vars) :
    SafeSubst x s (AtRow t q l r) :=
  ⟨trivial, safeSubst_row x s t ⟨q, l, r⟩ h11⟩

theorem subst_atRow (x : Nat) (s t q l r : Term) (hlo : 12 ≤ x) :
    (AtRow t q l r).subst x s = AtRow (t.subst x s) (q.subst x s) (l.subst x s) (r.subst x s) := by
  simp only [AtRow, Form.and, Form.le, Form.subst, Term.subst,
    if_neg (show (1 : Nat) ≠ x by omega), subst_row x s t ⟨q, l, r⟩ hlo]

theorem not_mem_freeVars_atRow {u : Nat} {t q l r : Term}
    (hlo : 8 ≤ u) (ht : u ∉ t.vars) (hq : u ∉ q.vars) (hl : u ∉ l.vars) (hr : u ∉ r.vars) :
    u ∉ (AtRow t q l r).freeVars :=
  not_mem_freeVars_and (by simp [Form.le, Form.freeVars, Term.vars, ht, show u ≠ 1 by omega])
    (not_mem_freeVars_row u t ⟨q, l, r⟩ hlo ht hq hl hr)

theorem safeSubst_atRowL (x : Nat) (s t q l r : Term)
    (h11 : 11 ∉ s.vars) (h35 : 35 ∉ s.vars) (h36 : 36 ∉ s.vars) :
    SafeSubst x s (AtRowL t q l r) := by
  unfold AtRowL
  refine Or.inr ⟨h35, Or.inr ⟨h36, trivial, trivial, safeSubst_atRow x s t q (.var 36) (push7T (.var 35) r) h11⟩⟩

theorem subst_atRowL (x : Nat) (s t q l r : Term) (hlo : 12 ≤ x) (h35 : x ≠ 35) (h36 : x ≠ 36) :
    (AtRowL t q l r).subst x s = AtRowL (t.subst x s) (q.subst x s) (l.subst x s) (r.subst x s) := by
  simp only [AtRowL, Form.ex, Form.and, Form.subst,
    if_neg (Ne.symm h35), if_neg (Ne.symm h36)]
  rw [subst_atRow x s t q (.var 36) (push7T (.var 35) r) hlo]
  simp only [push7T, radix, Term.subst, BeeperPA.PAControls.term_subst_num,
    if_neg (Ne.symm h35), if_neg (Ne.symm h36)]

theorem not_mem_freeVars_atRowL {u : Nat} {t q l r : Term}
    (hlo : 8 ≤ u) (ht : u ∉ t.vars) (hq : u ∉ q.vars) (hl : u ∉ l.vars) (hr : u ∉ r.vars) :
    u ∉ (AtRowL t q l r).freeVars := by
  apply not_mem_freeVars_ex
  by_cases h35 : u = 35
  · exact Or.inl h35
  · refine Or.inr (not_mem_freeVars_ex ?_)
    by_cases h36 : u = 36
    · exact Or.inl h36
    · refine Or.inr (not_mem_freeVars_and
        (by simp [Form.freeVars, Term.vars, radix, vars_num_eq, h35])
        (not_mem_freeVars_and
          (by simp [Form.freeVars, push7T, radix, Term.vars, vars_num_eq, hl, h35, h36])
          (not_mem_freeVars_atRow hlo ht hq (by simp [Term.vars, h36])
            (not_mem_vars_push7T u (.var 35) r (by simp [Term.vars, h35]) hr))))

theorem atRow_congr {Γ : List Form} {t t' q q' l l' r r' : Term}
    (ht : 11 ∉ t.vars) (ht' : 11 ∉ t'.vars)
    (hq : 11 ∉ q.vars) (hq' : 11 ∉ q'.vars)
    (hl : 11 ∉ l.vars) (hl' : 11 ∉ l'.vars)
    (hr : 11 ∉ r.vars) (hr' : 11 ∉ r'.vars)
    (et : Prov Γ (.eq t t')) (eq : Prov Γ (.eq q q'))
    (el : Prov Γ (.eq l l')) (er : Prov Γ (.eq r r'))
    (h : Prov Γ (AtRow t q l r)) : Prov Γ (AtRow t' q' l' r') := by
  let w := freshVar ([12] ++ t.vars ++ t'.vars ++ q.vars ++ q'.vars ++ l.vars ++ l'.vars ++ r.vars ++ r'.vars)
  have hbw : Below w ([12] ++ t.vars ++ t'.vars ++ q.vars ++ q'.vars ++ l.vars ++ l'.vars ++ r.vars ++ r'.vars) :=
    below_freshVar _
  have hw12 : 12 ≤ w := Nat.le_of_lt (hbw 12 (by simp))
  have hnot : ∀ u ∈ [t, t', q, q', l, l', r, r'], w ∉ u.vars := by
    intro u hu hm
    have hmem : w ∈ [12] ++ t.vars ++ t'.vars ++ q.vars ++ q'.vars ++ l.vars ++ l'.vars ++ r.vars ++ r'.vars := by
      rcases List.mem_cons.mp hu with rfl | hu; · simp [hm]
      rcases List.mem_cons.mp hu with rfl | hu; · simp [hm]
      rcases List.mem_cons.mp hu with rfl | hu; · simp [hm]
      rcases List.mem_cons.mp hu with rfl | hu; · simp [hm]
      rcases List.mem_cons.mp hu with rfl | hu; · simp [hm]
      rcases List.mem_cons.mp hu with rfl | hu; · simp [hm]
      rcases List.mem_cons.mp hu with rfl | hu; · simp [hm]
      have heq := List.mem_singleton.mp hu; subst heq; simp [hm]
    exact Nat.lt_irrefl w (hbw w hmem)
  have h1 : Prov Γ (AtRow t' q l r) := by
    have s := eqSubstCtx w t t' (AtRow (.var w) q l r)
      (safeSubst_atRow w t _ _ _ _ ht) (safeSubst_atRow w t' _ _ _ _ ht') et
      (by rw [subst_atRow w t _ _ _ _ hw12]
          simp [Term.subst, term_subst_of_not_free q w t (hnot q (by simp)),
                term_subst_of_not_free l w t (hnot l (by simp)),
                term_subst_of_not_free r w t (hnot r (by simp))]
          exact h)
    rw [subst_atRow w t' _ _ _ _ hw12] at s
    simpa [Term.subst, term_subst_of_not_free q w t' (hnot q (by simp)),
           term_subst_of_not_free l w t' (hnot l (by simp)),
           term_subst_of_not_free r w t' (hnot r (by simp))] using s
  have h2 : Prov Γ (AtRow t' q' l r) := by
    have s := eqSubstCtx w q q' (AtRow t' (.var w) l r)
      (safeSubst_atRow w q _ _ _ _ hq) (safeSubst_atRow w q' _ _ _ _ hq') eq
      (by rw [subst_atRow w q _ _ _ _ hw12]
          simp [Term.subst, term_subst_of_not_free t' w q (hnot t' (by simp)),
                term_subst_of_not_free l w q (hnot l (by simp)),
                term_subst_of_not_free r w q (hnot r (by simp))]
          exact h1)
    rw [subst_atRow w q' _ _ _ _ hw12] at s
    simpa [Term.subst, term_subst_of_not_free t' w q' (hnot t' (by simp)),
           term_subst_of_not_free l w q' (hnot l (by simp)),
           term_subst_of_not_free r w q' (hnot r (by simp))] using s
  have h3 : Prov Γ (AtRow t' q' l' r) := by
    have s := eqSubstCtx w l l' (AtRow t' q' (.var w) r)
      (safeSubst_atRow w l _ _ _ _ hl) (safeSubst_atRow w l' _ _ _ _ hl') el
      (by rw [subst_atRow w l _ _ _ _ hw12]
          simp [Term.subst, term_subst_of_not_free t' w l (hnot t' (by simp)),
                term_subst_of_not_free q' w l (hnot q' (by simp)),
                term_subst_of_not_free r w l (hnot r (by simp))]
          exact h2)
    rw [subst_atRow w l' _ _ _ _ hw12] at s
    simpa [Term.subst, term_subst_of_not_free t' w l' (hnot t' (by simp)),
           term_subst_of_not_free q' w l' (hnot q' (by simp)),
           term_subst_of_not_free r w l' (hnot r (by simp))] using s
  have s := eqSubstCtx w r r' (AtRow t' q' l' (.var w))
    (safeSubst_atRow w r _ _ _ _ hr) (safeSubst_atRow w r' _ _ _ _ hr') er
    (by rw [subst_atRow w r _ _ _ _ hw12]
        simp [Term.subst, term_subst_of_not_free t' w r (hnot t' (by simp)),
              term_subst_of_not_free q' w r (hnot q' (by simp)),
              term_subst_of_not_free l' w r (hnot l' (by simp))]
        exact h3)
  rw [subst_atRow w r' _ _ _ _ hw12] at s
  simpa [Term.subst, term_subst_of_not_free t' w r' (hnot t' (by simp)),
         term_subst_of_not_free q' w r' (hnot q' (by simp)),
         term_subst_of_not_free l' w r' (hnot l' (by simp))] using s

theorem atRowL_congr {Γ : List Form} {t t' q q' l l' r r' : Term}
    (ht : CleanTerm t) (ht' : CleanTerm t')
    (hq : CleanTerm q) (hq' : CleanTerm q')
    (hl : CleanTerm l) (hl' : CleanTerm l')
    (hr : CleanTerm r) (hr' : CleanTerm r')
    (et : Prov Γ (.eq t t')) (eq : Prov Γ (.eq q q'))
    (el : Prov Γ (.eq l l')) (er : Prov Γ (.eq r r'))
    (h : Prov Γ (AtRowL t q l r)) : Prov Γ (AtRowL t' q' l' r') := by
  let w := freshVar ([40] ++ t.vars ++ t'.vars ++ q.vars ++ q'.vars ++ l.vars ++ l'.vars ++ r.vars ++ r'.vars)
  have hbw : Below w ([40] ++ t.vars ++ t'.vars ++ q.vars ++ q'.vars ++ l.vars ++ l'.vars ++ r.vars ++ r'.vars) :=
    below_freshVar _
  have hw40 : 40 ≤ w := Nat.le_of_lt (hbw 40 (by simp))
  have hnot : ∀ u ∈ [t, t', q, q', l, l', r, r'], w ∉ u.vars := by
    intro u hu hm
    have hmem : w ∈ [40] ++ t.vars ++ t'.vars ++ q.vars ++ q'.vars ++ l.vars ++ l'.vars ++ r.vars ++ r'.vars := by
      rcases List.mem_cons.mp hu with rfl | hu; · simp [hm]
      rcases List.mem_cons.mp hu with rfl | hu; · simp [hm]
      rcases List.mem_cons.mp hu with rfl | hu; · simp [hm]
      rcases List.mem_cons.mp hu with rfl | hu; · simp [hm]
      rcases List.mem_cons.mp hu with rfl | hu; · simp [hm]
      rcases List.mem_cons.mp hu with rfl | hu; · simp [hm]
      rcases List.mem_cons.mp hu with rfl | hu; · simp [hm]
      have heq := List.mem_singleton.mp hu; subst heq; simp [hm]
    exact Nat.lt_irrefl w (hbw w hmem)
  have h1 : Prov Γ (AtRowL t' q l r) := by
    have s := eqSubstCtx w t t' (AtRowL (.var w) q l r)
      (safeSubst_atRowL w t _ _ _ _ ht.1 ht.2.2.2.2.2.1 ht.2.2.2.2.2.2.1)
      (safeSubst_atRowL w t' _ _ _ _ ht'.1 ht'.2.2.2.2.2.1 ht'.2.2.2.2.2.2.1) et
      (by rw [subst_atRowL w t _ _ _ _ (by omega) (by omega) (by omega)]
          simp [Term.subst, term_subst_of_not_free q w t (hnot q (by simp)),
                term_subst_of_not_free l w t (hnot l (by simp)),
                term_subst_of_not_free r w t (hnot r (by simp))]
          exact h)
    rw [subst_atRowL w t' _ _ _ _ (by omega) (by omega) (by omega)] at s
    simpa [Term.subst, term_subst_of_not_free q w t' (hnot q (by simp)),
           term_subst_of_not_free l w t' (hnot l (by simp)),
           term_subst_of_not_free r w t' (hnot r (by simp))] using s
  have h2 : Prov Γ (AtRowL t' q' l r) := by
    have s := eqSubstCtx w q q' (AtRowL t' (.var w) l r)
      (safeSubst_atRowL w q _ _ _ _ hq.1 hq.2.2.2.2.2.1 hq.2.2.2.2.2.2.1)
      (safeSubst_atRowL w q' _ _ _ _ hq'.1 hq'.2.2.2.2.2.1 hq'.2.2.2.2.2.2.1) eq
      (by rw [subst_atRowL w q _ _ _ _ (by omega) (by omega) (by omega)]
          simp [Term.subst, term_subst_of_not_free t' w q (hnot t' (by simp)),
                term_subst_of_not_free l w q (hnot l (by simp)),
                term_subst_of_not_free r w q (hnot r (by simp))]
          exact h1)
    rw [subst_atRowL w q' _ _ _ _ (by omega) (by omega) (by omega)] at s
    simpa [Term.subst, term_subst_of_not_free t' w q' (hnot t' (by simp)),
           term_subst_of_not_free l w q' (hnot l (by simp)),
           term_subst_of_not_free r w q' (hnot r (by simp))] using s
  have h3 : Prov Γ (AtRowL t' q' l' r) := by
    have s := eqSubstCtx w l l' (AtRowL t' q' (.var w) r)
      (safeSubst_atRowL w l _ _ _ _ hl.1 hl.2.2.2.2.2.1 hl.2.2.2.2.2.2.1)
      (safeSubst_atRowL w l' _ _ _ _ hl'.1 hl'.2.2.2.2.2.1 hl'.2.2.2.2.2.2.1) el
      (by rw [subst_atRowL w l _ _ _ _ (by omega) (by omega) (by omega)]
          simp [Term.subst, term_subst_of_not_free t' w l (hnot t' (by simp)),
                term_subst_of_not_free q' w l (hnot q' (by simp)),
                term_subst_of_not_free r w l (hnot r (by simp))]
          exact h2)
    rw [subst_atRowL w l' _ _ _ _ (by omega) (by omega) (by omega)] at s
    simpa [Term.subst, term_subst_of_not_free t' w l' (hnot t' (by simp)),
           term_subst_of_not_free q' w l' (hnot q' (by simp)),
           term_subst_of_not_free r w l' (hnot r (by simp))] using s
  have s := eqSubstCtx w r r' (AtRowL t' q' l' (.var w))
    (safeSubst_atRowL w r _ _ _ _ hr.1 hr.2.2.2.2.2.1 hr.2.2.2.2.2.2.1)
    (safeSubst_atRowL w r' _ _ _ _ hr'.1 hr'.2.2.2.2.2.1 hr'.2.2.2.2.2.2.1) er
    (by rw [subst_atRowL w r _ _ _ _ (by omega) (by omega) (by omega)]
        simp [Term.subst, term_subst_of_not_free t' w r (hnot t' (by simp)),
              term_subst_of_not_free q' w r (hnot q' (by simp)),
              term_subst_of_not_free l' w r (hnot l' (by simp))]
        exact h3)
  rw [subst_atRowL w r' _ _ _ _ (by omega) (by omega) (by omega)] at s
  simpa [Term.subst, term_subst_of_not_free t' w r' (hnot t' (by simp)),
         term_subst_of_not_free q' w r' (hnot q' (by simp)),
         term_subst_of_not_free l' w r' (hnot l' (by simp))] using s

/-! ## 3. Radix-7 Division & `AtRowL` Equivalence Lemmas -/

/-- Uniqueness of radix-7 decomposition `d1 + 7 * q1 = d2 + 7 * q2` (`d1, d2 < 7`). -/
theorem push7T_inj {Γ : List Form} {d1 q1 d2 q2 : Term}
    (hd1 : Prov Γ (.lt d1 radix)) (hd2 : Prov Γ (.lt d2 radix))
    (heq : Prov Γ (.eq (push7T d1 q1) (push7T d2 q2))) :
    Prov Γ (.and (.eq d1 d2) (.eq q1 q2)) := by
  have he1 : Prov Γ (.eq (push7T d1 q1) (.add (.mul q1 radix) d1)) :=
    eqTrans (addComm d1 (.mul radix q1)) (congrAddL d1 (mulComm radix q1))
  have he2 : Prov Γ (.eq (push7T d1 q1) (.add (.mul q2 radix) d2)) :=
    eqTrans heq (eqTrans (addComm d2 (.mul radix q2)) (congrAddL d2 (mulComm radix q2)))
  have hd : Prov Γ (.eq d1 d2) := div_rem_unique hd1 hd2 he1 he2
  -- Cancel `d1 = d2` and divide by `7 > 0`
  have hmul : Prov Γ (.eq (.mul radix q1) (.mul radix q2)) :=
    addCancelL (eqTrans heq (congrAddL (.mul radix q2) (eqSymm hd)))
  have hq : Prov Γ (.eq q1 q2) := by
    refine triCases q1 q2 ?_ assumeHead ?_
    · have hlt : Prov (.lt q1 q2 :: Γ) (.lt (.mul radix q1) (.mul radix q2)) := by
        have hle : Prov (.lt q1 q2 :: Γ) (.le (.mul radix (.succ q1)) (.mul radix q2)) :=
          mulLeMulL radix (succLeOfLt assumeHead)
        have hstep : Prov (.lt q1 q2 :: Γ) (.lt (.mul radix q1) (.mul radix (.succ q1))) := by
          have h1 : Prov (.lt q1 q2 :: Γ) (.lt (.add (.mul radix q1) .zero) (.add (.mul radix q1) radix)) :=
            addLtAddL (.mul radix q1) (ofDerives seven_pos)
          have h2 := ltRwL (.add (.mul radix q1) radix) (addZero (.mul radix q1)) h1
          exact ltRwR (.mul radix q1) (eqSymm (mulSucc radix q1)) h2
        exact ltLeTransCtx hstep hle
      exact botE (negE (ltIrrefl (.mul radix q2)) (ltRwL _ (weakHead hmul) hlt))
    · have hlt : Prov (.lt q2 q1 :: Γ) (.lt (.mul radix q2) (.mul radix q1)) := by
        have hle : Prov (.lt q2 q1 :: Γ) (.le (.mul radix (.succ q2)) (.mul radix q1)) :=
          mulLeMulL radix (succLeOfLt assumeHead)
        have hstep : Prov (.lt q2 q1 :: Γ) (.lt (.mul radix q2) (.mul radix (.succ q2))) := by
          have h1 : Prov (.lt q2 q1 :: Γ) (.lt (.add (.mul radix q2) .zero) (.add (.mul radix q2) radix)) :=
            addLtAddL (.mul radix q2) (ofDerives seven_pos)
          have h2 := ltRwL (.add (.mul radix q2) radix) (addZero (.mul radix q2)) h1
          exact ltRwR (.mul radix q2) (eqSymm (mulSucc radix q2)) h2
        exact ltLeTransCtx hstep hle
      exact botE (negE (ltIrrefl (.mul radix q1)) (ltRwL _ (eqSymm (weakHead hmul)) hlt))
  exact andI hd hq

/-- Every term `l` has a radix-7 decomposition `∃ d < 7, ∃ lTail, l = d + 7 * lTail`. -/
theorem radix7_decomp {Γ : List Form} (l : Term) (hl : CleanTerm l) :
    Prov Γ (.ex 35 (.ex 36 (.and (.lt (.var 35) radix) (.eq l (push7T (.var 35) (.var 36)))))) := by
  let P (u : Term) : Form :=
    .ex 35 (.ex 36 (.and (.lt (.var 35) radix) (.eq u (push7T (.var 35) (.var 36)))))
  have hPsub : ∀ u : Term, (P (.var 40)).subst 40 u = P u := by
    intro u
    simp [P, Form.ex, Form.and, Form.subst, push7T, radix, Term.subst,
          BeeperPA.PAControls.term_subst_num]
  have hClosed : Derives (.all 40 (P (.var 40))) := by
    refine indOn 40 (P (.var 40)) (freshInCtx_nil 40) ?_ ?_
    · rw [hPsub .zero]
      refine exI_eq 35 .zero _
        (.ex 36 (.and (.lt .zero radix) (.eq .zero (push7T .zero (.var 36)))))
        (safe_zero 35 _)
        (by simp [Form.ex, Form.and, Form.subst, push7T, radix, Term.subst,
                  BeeperPA.PAControls.term_subst_num]) ?_
      refine exI_eq 36 .zero _
        (.and (.lt .zero radix) (.eq .zero (push7T .zero .zero)))
        (safe_zero 36 _)
        (by simp [Form.and, Form.subst, push7T, radix, Term.subst,
                  BeeperPA.PAControls.term_subst_num]) ?_
      exact andI (ofDerives seven_pos) (ofDerives zero_eq_push7_zero)
    · rw [hPsub (.succ (.var 40))]
      refine exE2 35 36
        (freshInCtx_cons (not_mem_freeVars_ex_self 35 _) (freshInCtx_nil 35))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 36 _))) (freshInCtx_nil 36))
        (not_mem_freeVars_ex_self 35 _)
        (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 36 _))) assumeHead ?_
      refine ltSuccE (andEL assumeHead) ?_ ?_
      · have hlt7 : Prov (.lt (.var 35) (.num 6) ::
            .and (.lt (.var 35) radix) (.eq (.var 40) (push7T (.var 35) (.var 36))) :: [P (.var 40)])
            (.lt (.succ (.var 35)) radix) := succLtSucc assumeHead
        have heq : Prov (.lt (.var 35) (.num 6) ::
            .and (.lt (.var 35) radix) (.eq (.var 40) (push7T (.var 35) (.var 36))) :: [P (.var 40)])
            (.eq (.succ (.var 40)) (push7T (.succ (.var 35)) (.var 36))) :=
          eqTrans (congrSucc (andER (weakHead assumeHead)))
            (eqSymm (succAdd (.var 35) (.mul radix (.var 36))))
        refine exI_eq 35 (.succ (.var 35)) _
          (.ex 36 (.and (.lt (.succ (.var 35)) radix)
            (.eq (.succ (.var 40)) (push7T (.succ (.var 35)) (.var 36)))))
          (safe_succ_self 35 _)
          (by simp [Form.ex, Form.and, Form.subst, push7T, radix, Term.subst,
                    BeeperPA.PAControls.term_subst_num]) ?_
        exact exI_self 36 _ (andI hlt7 heq)
      · have heq6 : Prov (.eq (.var 35) (.num 6) ::
            .and (.lt (.var 35) radix) (.eq (.var 40) (push7T (.var 35) (.var 36))) :: [P (.var 40)])
            (.eq (.succ (.var 40)) (.add radix (.mul radix (.var 36)))) :=
          eqTrans (congrSucc (andER (weakHead assumeHead)))
            (eqTrans (eqSymm (succAdd (.var 35) (.mul radix (.var 36))))
              (congrAddL (.mul radix (.var 36)) (congrSucc assumeHead)))
        have heq7 : Prov (.eq (.var 35) (.num 6) ::
            .and (.lt (.var 35) radix) (.eq (.var 40) (push7T (.var 35) (.var 36))) :: [P (.var 40)])
            (.eq (.add radix (.mul radix (.var 36))) (push7T .zero (.succ (.var 36)))) :=
          eqTrans (addComm radix (.mul radix (.var 36)))
            (eqTrans (eqSymm (mulSucc radix (.var 36))) (eqSymm (zeroAdd (.mul radix (.succ (.var 36))))))
        have heq := eqTrans heq6 heq7
        refine exI_eq 35 .zero _
          (.ex 36 (.and (.lt .zero radix) (.eq (.succ (.var 40)) (push7T .zero (.var 36)))))
          (safe_zero 35 _)
          (by simp [Form.ex, Form.and, Form.subst, push7T, radix, Term.subst,
                    BeeperPA.PAControls.term_subst_num]) ?_
        refine exI_eq 36 (.succ (.var 36)) _
          (.and (.lt .zero radix) (.eq (.succ (.var 40)) (push7T .zero (.succ (.var 36)))))
          (safe_succ_self 36 _)
          (by simp [Form.and, Form.subst, push7T, radix, Term.subst,
                    BeeperPA.PAControls.term_subst_num]) ?_
        exact andI (ofDerives seven_pos) heq
  have hsL : SafeSubst 40 l (P (.var 40)) :=
    Or.inr ⟨hl.2.2.2.2.2.1, Or.inr ⟨hl.2.2.2.2.2.2.1, trivial, trivial⟩⟩
  have hInst := allE 40 l (P (.var 40)) hsL (ofDerives (Γ := Γ) hClosed)
  rwa [hPsub l] at hInst

/-! ## 4. Clean `AtRowL` Introduction / Elimination & `AtRow` Step Rules -/

theorem atRowL_intro {Γ : List Form} {t q lTail r d : Term}
    (ht : CleanTerm t) (hq : CleanTerm q) (hl : CleanTerm lTail) (hr : CleanTerm r) (hd : CleanTerm d)
    (hdLt : Prov Γ (.lt d radix))
    (hRow : Prov Γ (AtRow t q lTail (push7T d r))) :
    Prov Γ (AtRowL t q (push7T d lTail) r) := by
  refine exI_eq 35 d _
    (.ex 36 (.and (.lt d radix)
      (.and (.eq (push7T d lTail) (push7T d (.var 36))) (AtRow t q (.var 36) (push7T d r)))))
    (Or.inr ⟨hd.2.2.2.2.2.2.1, trivial, trivial, safeSubst_atRow 35 d _ _ _ _ hd.1⟩) ?_ ?_
  · simp only [Form.ex, Form.and, Form.subst, if_neg (by decide : (36 : Nat) ≠ 35)]
    rw [subst_atRow 35 d t q (.var 36) (push7T (.var 35) r) (by decide)]
    simp only [push7T, radix, Term.subst, BeeperPA.PAControls.term_subst_num, ite_true,
      if_neg (by decide : (36 : Nat) ≠ 35),
      term_subst_of_not_free t 35 d ht.2.2.2.2.2.1,
      term_subst_of_not_free q 35 d hq.2.2.2.2.2.1,
      term_subst_of_not_free lTail 35 d hl.2.2.2.2.2.1,
      term_subst_of_not_free r 35 d hr.2.2.2.2.2.1,
      term_subst_of_not_free d 35 d hd.2.2.2.2.2.1]
  · refine exI_eq 36 lTail _
      (.and (.lt d radix)
        (.and (.eq (push7T d lTail) (push7T d lTail)) (AtRow t q lTail (push7T d r))))
      ⟨trivial, trivial, safeSubst_atRow 36 lTail _ _ _ _ hl.1⟩ ?_
      (andI hdLt (andI (eqRefl (push7T d lTail)) hRow))
    simp only [Form.and, Form.subst]
    rw [subst_atRow 36 lTail t q (.var 36) (push7T d r) (by decide)]
    simp only [push7T, radix, Term.subst, BeeperPA.PAControls.term_subst_num, ite_true,
      term_subst_of_not_free t 36 lTail ht.2.2.2.2.2.2.1,
      term_subst_of_not_free q 36 lTail hq.2.2.2.2.2.2.1,
      term_subst_of_not_free lTail 36 lTail hl.2.2.2.2.2.2.1,
      term_subst_of_not_free r 36 lTail hr.2.2.2.2.2.2.1,
      term_subst_of_not_free d 36 lTail hd.2.2.2.2.2.2.1]

theorem atRowL_elim {Γ : List Form} {t q lTail r d : Term}
    (ht : CleanTerm t) (hq : CleanTerm q) (hl : CleanTerm lTail) (hr : CleanTerm r) (hd : CleanTerm d)
    (h35Γ : FreshInCtx 35 Γ) (h36Γ : FreshInCtx 36 Γ)
    (hdLt : Prov Γ (.lt d radix))
    (hL : Prov Γ (AtRowL t q (push7T d lTail) r)) :
    Prov Γ (AtRow t q lTail (push7T d r)) := by
  have hGoal35 : 35 ∉ (AtRow t q lTail (push7T d r)).freeVars :=
    not_mem_freeVars_atRow (by decide) ht.2.2.2.2.2.1 hq.2.2.2.2.2.1 hl.2.2.2.2.2.1
      (not_mem_vars_push7T 35 d r hd.2.2.2.2.2.1 hr.2.2.2.2.2.1)
  have hGoal36 : 36 ∉ (AtRow t q lTail (push7T d r)).freeVars :=
    not_mem_freeVars_atRow (by decide) ht.2.2.2.2.2.2.1 hq.2.2.2.2.2.2.1 hl.2.2.2.2.2.2.1
      (not_mem_vars_push7T 36 d r hd.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.1)
  refine exE2 35 36 h35Γ h36Γ hGoal35 hGoal36 hL ?_
  let Δ := (.and (.lt (.var 35) radix)
    (.and (.eq (push7T d lTail) (push7T (.var 35) (.var 36)))
          (AtRow t q (.var 36) (push7T (.var 35) r)))) :: Γ
  have hlt35 : Prov Δ (.lt (.var 35) radix) := andEL assumeHead
  have heqL : Prov Δ (.eq (push7T d lTail) (push7T (.var 35) (.var 36))) := andEL (andER assumeHead)
  have hRow36 : Prov Δ (AtRow t q (.var 36) (push7T (.var 35) r)) := andER (andER assumeHead)
  have hinj : Prov Δ (.and (.eq d (.var 35)) (.eq lTail (.var 36))) :=
    push7T_inj (weakHead hdLt) hlt35 heqL
  exact atRow_congr ht.1 ht.1 hq.1 hq.1 (by decide) hl.1
    (not_mem_vars_push7T 11 (.var 35) r (by decide) hr.1)
    (not_mem_vars_push7T 11 d r hd.1 hr.1)
    (eqRefl t) (eqRefl q) (eqSymm (andER hinj))
    (congrAdd (eqSymm (andEL hinj)) (eqRefl (.mul radix r)))
    hRow36

theorem atRowL_zero_to_atRow {Γ : List Form} {t q r : Term}
    (ht : CleanTerm t) (hq : CleanTerm q) (hr : CleanTerm r)
    (h35Γ : FreshInCtx 35 Γ) (h36Γ : FreshInCtx 36 Γ)
    (hL : Prov Γ (AtRowL t q .zero r)) :
    Prov Γ (AtRow t q .zero (push7 dG r)) := by
  have hL' : Prov Γ (AtRowL t q (push7T (.num 0) .zero) r) :=
    atRowL_congr ht ht hq hq clean_zero (clean_push7 0 clean_zero) hr hr
      (eqRefl t) (eqRefl q) (ofDerives zero_eq_push7_zero) (eqRefl r) hL
  exact atRowL_elim ht hq clean_zero hr (clean_num 0) h35Γ h36Γ (ofDerives seven_pos) hL'

theorem atRow_to_atRowL_zero {Γ : List Form} {t q r : Term}
    (ht : CleanTerm t) (hq : CleanTerm q) (hr : CleanTerm r)
    (hR : Prov Γ (AtRow t q .zero (push7 dG r))) :
    Prov Γ (AtRowL t q .zero r) := by
  have hL := atRowL_intro ht hq clean_zero hr (clean_num 0) (ofDerives seven_pos) hR
  exact atRowL_congr ht ht hq hq (clean_push7 0 clean_zero) clean_zero hr hr
    (eqRefl t) (eqRefl q) (eqSymm (ofDerives zero_eq_push7_zero)) (eqRefl r) hL

/-- Execute any right-moving arm of `guard` inside `PAKit.ND.Prov`. -/
theorem stepR {Γ : List Form} {q d q' w : Nat}
    (hArm : Derives (guardRightSpec q d q' w))
    {t l r : Term} (ht : CleanTerm t) (hl : CleanTerm l) (hr : CleanTerm r)
    (hTr : Prov Γ guardTrace)
    (hAt : Prov Γ (AtRow t (.num q) l (push7 d r))) :
    Prov Γ (AtRow (.succ t) (.num q') (push7 w l) r) := by
  have hInst := instantiate_right_step hArm t l r ht.1 hl.1 hr.1 ht.2.1 ht.2.2.1 hl.2.2.1
  have hRes := impE (impE (impE (ofDerives hInst) hTr) (andEL hAt)) (andER hAt)
  exact andI (succLeOfLt (andEL hRes)) (andER hRes)

/-- Execute any right-moving arm reading blank `d = 0` on an empty right tape `r = 0`. -/
theorem stepR_blank {Γ : List Form} {q q' w : Nat}
    (hArm : Derives (guardRightSpec q dG q' w))
    {t l : Term} (ht : CleanTerm t) (hl : CleanTerm l)
    (hTr : Prov Γ guardTrace)
    (hAt : Prov Γ (AtRow t (.num q) l .zero)) :
    Prov Γ (AtRow (.succ t) (.num q') (push7 w l) .zero) := by
  have hAt' : Prov Γ (AtRow t (.num q) l (push7 dG .zero)) :=
    atRow_congr ht.1 ht.1 (not_mem_vars_num 11 q) (not_mem_vars_num 11 q)
      hl.1 hl.1 (by decide) (not_mem_vars_push7 11 dG .zero (by decide))
      (eqRefl t) (eqRefl _) (eqRefl l) (ofDerives zero_eq_push7_zero) hAt
  exact stepR hArm ht hl clean_zero hTr hAt'

/-- Execute any left-moving arm of `guard` from `AtRow t q l (push7 d r)` directly into
    `AtRowL (S t) q' l (push7 w r)` — works uniformly whether `l = 0` or `l > 0`! -/
theorem stepL_atL {Γ : List Form} {q d q' w : Nat}
    (hArm : Derives (guardLeftSpec q d q' w))
    {t l r : Term} (ht : CleanTerm t) (hl : CleanTerm l) (hr : CleanTerm r)
    (h35Γ : FreshInCtx 35 Γ) (h36Γ : FreshInCtx 36 Γ)
    (hTr : Prov Γ guardTrace)
    (hAt : Prov Γ (AtRow t (.num q) l (push7 d r))) :
    Prov Γ (AtRowL (.succ t) (.num q') l (push7 w r)) := by
  have hGoal35 : 35 ∉ (AtRowL (.succ t) (.num q') l (push7 w r)).freeVars :=
    not_mem_freeVars_atRowL (by decide) ht.2.2.2.2.2.1 (not_mem_vars_num 35 q')
      hl.2.2.2.2.2.1 (not_mem_vars_push7 35 w r hr.2.2.2.2.2.1)
  have hGoal36 : 36 ∉ (AtRowL (.succ t) (.num q') l (push7 w r)).freeVars :=
    not_mem_freeVars_atRowL (by decide) ht.2.2.2.2.2.2.1 (not_mem_vars_num 36 q')
      hl.2.2.2.2.2.2.1 (not_mem_vars_push7 36 w r hr.2.2.2.2.2.2.1)
  refine exE2 35 36 h35Γ h36Γ hGoal35 hGoal36 (radix7_decomp l hl) ?_
  let Δ := (.and (.lt (.var 35) radix) (.eq l (push7T (.var 35) (.var 36)))) :: Γ
  have hlt35 : Prov Δ (.lt (.var 35) radix) := andEL assumeHead
  have heqL : Prov Δ (.eq l (push7T (.var 35) (.var 36))) := andER assumeHead
  have hAt' : Prov Δ (AtRow t (.num q) (push7T (.var 35) (.var 36)) (push7 d r)) :=
    atRow_congr ht.1 ht.1 (not_mem_vars_num 11 q) (not_mem_vars_num 11 q)
      hl.1 (not_mem_vars_push7T 11 (.var 35) (.var 36) (by decide) (by decide))
      (not_mem_vars_push7 11 d r hr.1) (not_mem_vars_push7 11 d r hr.1)
      (eqRefl t) (eqRefl _) heqL (eqRefl _) (weakHead hAt)
  have hInst := instantiate_left_step hArm t (.var 36) r (.var 35)
    ht.1 (by decide) hr.1 (by decide) ht.2.1 ht.2.2.1 ht.2.2.2.1
    (by decide) (by decide) hr.2.2.2.1
  have hStep := impE (impE (impE (impE (ofDerives hInst) (weakHead hTr)) hlt35)
    (andEL hAt')) (andER hAt')
  have hNext : Prov Δ (AtRow (.succ t) (.num q') (.var 36) (push7T (.var 35) (push7 w r))) :=
    andI (succLeOfLt (andEL hStep)) (andER hStep)
  exact exI_self 35 _ (exI_self 36 _ (andI hlt35 (andI heqL hNext)))

/-- Execute any left-moving arm reading blank `d = 0` on an empty right tape `r = 0`. -/
theorem stepL_rblank_atL {Γ : List Form} {q q' w : Nat}
    (hArm : Derives (guardLeftSpec q dG q' w))
    {t l : Term} (ht : CleanTerm t) (hl : CleanTerm l)
    (h35Γ : FreshInCtx 35 Γ) (h36Γ : FreshInCtx 36 Γ)
    (hTr : Prov Γ guardTrace)
    (hAt : Prov Γ (AtRow t (.num q) l .zero)) :
    Prov Γ (AtRowL (.succ t) (.num q') l (push7 w .zero)) := by
  have hAt' : Prov Γ (AtRow t (.num q) l (push7 dG .zero)) :=
    atRow_congr ht.1 ht.1 (not_mem_vars_num 11 q) (not_mem_vars_num 11 q)
      hl.1 hl.1 (by decide) (not_mem_vars_push7 11 dG .zero (by decide))
      (eqRefl t) (eqRefl _) (eqRefl l) (ofDerives zero_eq_push7_zero) hAt
  exact stepL_atL hArm ht hl clean_zero h35Γ h36Γ hTr hAt'

/-! ## 5. Unified Weak & Strict Reachability Combinators (`Reach`, `ReachW/S/WL/SL`) -/

theorem safeSubst_atMode (isL : Bool) (x : Nat) (s t q l r : Term)
    (h11 : 11 ∉ s.vars) (h35 : 35 ∉ s.vars) (h36 : 36 ∉ s.vars) :
    SafeSubst x s (AtMode isL t q l r) := by
  cases isL with
  | false => exact safeSubst_atRow x s t q l r h11
  | true => exact safeSubst_atRowL x s t q l r h11 h35 h36

theorem subst_atMode (isL : Bool) (x : Nat) (s t q l r : Term)
    (hlo : 12 ≤ x) (h35 : x ≠ 35) (h36 : x ≠ 36) :
    (AtMode isL t q l r).subst x s =
      AtMode isL (t.subst x s) (q.subst x s) (l.subst x s) (r.subst x s) := by
  cases isL with
  | false => exact subst_atRow x s t q l r hlo
  | true => exact subst_atRowL x s t q l r hlo h35 h36

theorem not_mem_freeVars_atMode {isL : Bool} {u : Nat} {t q l r : Term}
    (hlo : 8 ≤ u) (ht : u ∉ t.vars) (hq : u ∉ q.vars) (hl : u ∉ l.vars) (hr : u ∉ r.vars) :
    u ∉ (AtMode isL t q l r).freeVars := by
  cases isL with
  | false => exact not_mem_freeVars_atRow hlo ht hq hl hr
  | true => exact not_mem_freeVars_atRowL hlo ht hq hl hr

theorem atMode_congr {Γ : List Form} {isL : Bool} {t t' q q' l l' r r' : Term}
    (ht : CleanTerm t) (ht' : CleanTerm t')
    (hq : CleanTerm q) (hq' : CleanTerm q')
    (hl : CleanTerm l) (hl' : CleanTerm l')
    (hr : CleanTerm r) (hr' : CleanTerm r')
    (et : Prov Γ (.eq t t')) (eq : Prov Γ (.eq q q'))
    (el : Prov Γ (.eq l l')) (er : Prov Γ (.eq r r'))
    (h : Prov Γ (AtMode isL t q l r)) : Prov Γ (AtMode isL t' q' l' r') := by
  cases isL with
  | false =>
    exact atRow_congr ht.1 ht'.1 hq.1 hq'.1 hl.1 hl'.1 hr.1 hr'.1 et eq el er h
  | true =>
    exact atRowL_congr ht ht' hq hq' hl hl' hr hr' et eq el er h

theorem safeSubst_timeRel (strict : Bool) (x : Nat) (s a b : Term) :
    SafeSubst x s (TimeRel strict a b) := by
  cases strict <;> trivial

theorem subst_timeRel (strict : Bool) (x : Nat) (s a b : Term) :
    (TimeRel strict a b).subst x s = TimeRel strict (a.subst x s) (b.subst x s) := by
  cases strict with
  | false => rfl
  | true => rfl

theorem not_mem_freeVars_timeRel {strict : Bool} {u : Nat} {a b : Term}
    (ha : u ∉ a.vars) (hb : u ∉ b.vars) : u ∉ (TimeRel strict a b).freeVars := by
  cases strict with
  | false => simp [TimeRel, Form.le, Form.freeVars, Term.vars, ha, hb]
  | true => simp [TimeRel, Form.freeVars, ha, hb]

theorem timeRel_rwL {Γ : List Form} {strict : Bool} {a a' : Term} (b : Term)
    (heq : Prov Γ (.eq a a')) (h : Prov Γ (TimeRel strict a b)) :
    Prov Γ (TimeRel strict a' b) := by
  cases strict with
  | false => exact leRwL b heq h
  | true => exact ltRwL b heq h

theorem timeRel_rwR {Γ : List Form} {strict : Bool} (a : Term) {b b' : Term}
    (heq : Prov Γ (.eq b b')) (h : Prov Γ (TimeRel strict a b)) :
    Prov Γ (TimeRel strict a b') := by
  cases strict with
  | false => exact leRwR a heq h
  | true => exact ltRwR a heq h

theorem timeRel_trans {Γ : List Form} {s1 s2 : Bool} {a b c : Term}
    (h1 : Prov Γ (TimeRel s1 a b)) (h2 : Prov Γ (TimeRel s2 b c)) :
    Prov Γ (TimeRel (s1 || s2) a c) := by
  cases s1 <;> cases s2
  · exact leTransCtx h1 h2
  · exact leLtTransCtx h1 h2
  · exact ltLeTransCtx h1 h2
  · exact ltTransCtx h1 h2

theorem safeSubst_reach (strict isL : Bool) (x : Nat) (s t q l r : Term)
    (h11 : 11 ∉ s.vars) (h35 : 35 ∉ s.vars) (h36 : 36 ∉ s.vars) (h37 : 37 ∉ s.vars) :
    SafeSubst x s (Reach strict isL t q l r) := by
  unfold Reach
  exact Or.inr ⟨h37, safeSubst_timeRel strict x s t (.var 37),
    safeSubst_atMode isL x s (.var 37) q l r h11 h35 h36⟩

theorem subst_reach (strict isL : Bool) (x : Nat) (s t q l r : Term)
    (hlo : 12 ≤ x) (h35 : x ≠ 35) (h36 : x ≠ 36) (h37 : x ≠ 37) :
    (Reach strict isL t q l r).subst x s =
      Reach strict isL (t.subst x s) (q.subst x s) (l.subst x s) (r.subst x s) := by
  simp only [Reach, Form.ex, Form.and, Form.subst, if_neg (Ne.symm h37)]
  rw [subst_timeRel strict x s t (.var 37), subst_atMode isL x s (.var 37) q l r hlo h35 h36]
  simp only [Term.subst, if_neg (Ne.symm h37)]

theorem not_mem_freeVars_reach {strict isL : Bool} {u : Nat} {t q l r : Term}
    (hlo : 8 ≤ u) (ht : u ∉ t.vars) (hq : u ∉ q.vars) (hl : u ∉ l.vars) (hr : u ∉ r.vars) :
    u ∉ (Reach strict isL t q l r).freeVars := by
  apply not_mem_freeVars_ex
  by_cases h37 : u = 37
  · exact Or.inl h37
  · refine Or.inr (not_mem_freeVars_and
      (not_mem_freeVars_timeRel ht (by simp [Term.vars, h37]))
      (not_mem_freeVars_atMode hlo (by simp [Term.vars, h37]) hq hl hr))

theorem reach_intro {Γ : List Form} {strict isL : Bool} {t t' q' l' r' : Term}
    (ht : CleanTerm t) (ht' : CleanTerm t') (hq' : CleanTerm q') (hl' : CleanTerm l') (hr' : CleanTerm r')
    (hrel : Prov Γ (TimeRel strict t t')) (hAt : Prov Γ (AtMode isL t' q' l' r')) :
    Prov Γ (Reach strict isL t q' l' r') := by
  refine exI_eq 37 t' _ _
    ⟨safeSubst_timeRel strict 37 t' t (.var 37),
     safeSubst_atMode isL 37 t' (.var 37) q' l' r' ht'.1 ht'.2.2.2.2.2.1 ht'.2.2.2.2.2.2.1⟩
    ?_ (andI hrel hAt)
  simp only [Form.and, Form.subst]
  rw [subst_timeRel strict 37 t' t (.var 37),
      subst_atMode isL 37 t' (.var 37) q' l' r' (by decide) (by decide) (by decide)]
  simp only [Term.subst, ite_true,
    term_subst_of_not_free t 37 t' ht.2.2.2.2.2.2.2,
    term_subst_of_not_free q' 37 t' hq'.2.2.2.2.2.2.2,
    term_subst_of_not_free l' 37 t' hl'.2.2.2.2.2.2.2,
    term_subst_of_not_free r' 37 t' hr'.2.2.2.2.2.2.2]

theorem reachW_intro {Γ : List Form} {t t' q' l' r' : Term}
    (ht : CleanTerm t) (ht' : CleanTerm t') (hq' : CleanTerm q') (hl' : CleanTerm l') (hr' : CleanTerm r')
    (hle : Prov Γ (.le t t')) (hAt : Prov Γ (AtRow t' q' l' r')) :
    Prov Γ (ReachW t q' l' r') :=
  reach_intro ht ht' hq' hl' hr' hle hAt

theorem reachS_intro {Γ : List Form} {t t' q' l' r' : Term}
    (ht : CleanTerm t) (ht' : CleanTerm t') (hq' : CleanTerm q') (hl' : CleanTerm l') (hr' : CleanTerm r')
    (hlt : Prov Γ (.lt t t')) (hAt : Prov Γ (AtRow t' q' l' r')) :
    Prov Γ (ReachS t q' l' r') :=
  reach_intro ht ht' hq' hl' hr' hlt hAt

theorem reachWL_intro {Γ : List Form} {t t' q' l' r' : Term}
    (ht : CleanTerm t) (ht' : CleanTerm t') (hq' : CleanTerm q') (hl' : CleanTerm l') (hr' : CleanTerm r')
    (hle : Prov Γ (.le t t')) (hAt : Prov Γ (AtRowL t' q' l' r')) :
    Prov Γ (ReachWL t q' l' r') :=
  reach_intro ht ht' hq' hl' hr' hle hAt

theorem reachSL_intro {Γ : List Form} {t t' q' l' r' : Term}
    (ht : CleanTerm t) (ht' : CleanTerm t') (hq' : CleanTerm q') (hl' : CleanTerm l') (hr' : CleanTerm r')
    (hlt : Prov Γ (.lt t t')) (hAt : Prov Γ (AtRowL t' q' l' r')) :
    Prov Γ (ReachSL t q' l' r') :=
  reach_intro ht ht' hq' hl' hr' hlt hAt

theorem reach_refl {Γ : List Form} {isL : Bool} {t q l r : Term}
    (ht : CleanTerm t) (hq : CleanTerm q) (hl : CleanTerm l) (hr : CleanTerm r)
    (hAt : Prov Γ (AtMode isL t q l r)) : Prov Γ (Reach false isL t q l r) :=
  reach_intro ht ht hq hl hr (leRefl t) hAt

theorem reachW_refl {Γ : List Form} {t q l r : Term}
    (ht : CleanTerm t) (hq : CleanTerm q) (hl : CleanTerm l) (hr : CleanTerm r)
    (hAt : Prov Γ (AtRow t q l r)) : Prov Γ (ReachW t q l r) :=
  reach_refl ht hq hl hr hAt

theorem reachWL_refl {Γ : List Form} {t q l r : Term}
    (ht : CleanTerm t) (hq : CleanTerm q) (hl : CleanTerm l) (hr : CleanTerm r)
    (hAt : Prov Γ (AtRowL t q l r)) : Prov Γ (ReachWL t q l r) :=
  reach_refl ht hq hl hr hAt

theorem reach_weaken {Γ : List Form} {isL : Bool} {t q' l' r' : Term}
    (h37Γ : FreshInCtx 37 Γ)
    (hS : Prov Γ (Reach true isL t q' l' r')) : Prov Γ (Reach false isL t q' l' r') :=
  exE 37 h37Γ (not_mem_freeVars_ex_self 37 _) hS
    (exI_self 37 _ (andI (leOfLt (andEL assumeHead)) (andER assumeHead)))

theorem reachW_of_reachS {Γ : List Form} {t q' l' r' : Term}
    (h37Γ : FreshInCtx 37 Γ)
    (hS : Prov Γ (ReachS t q' l' r')) : Prov Γ (ReachW t q' l' r') :=
  reach_weaken h37Γ hS

theorem reachWL_of_reachSL {Γ : List Form} {t q' l' r' : Term}
    (h37Γ : FreshInCtx 37 Γ)
    (hS : Prov Γ (ReachSL t q' l' r')) : Prov Γ (ReachWL t q' l' r') :=
  reach_weaken h37Γ hS

/-- Unified transitivity across all 16 combinations of `(strict1, strict2, mode1, mode2)`.
    Provides a fresh `w ≥ 40` (`CleanTerm (.var w)`) for the intermediate time variable! -/
theorem reach_trans {Γ : List Form} {s1 s2 m1 m2 : Bool} {t q1 l1 r1 q2 l2 r2 : Term}
    (h37Γ : FreshInCtx 37 Γ) (ht : CleanTerm t)
    (h1 : Prov Γ (Reach s1 m1 t q1 l1 r1))
    (h2 : ∀ (w : Nat), 40 ≤ w → FreshInCtx w Γ →
      w ∉ t.vars → w ∉ q1.vars → w ∉ l1.vars → w ∉ r1.vars →
      w ∉ q2.vars → w ∉ l2.vars → w ∉ r2.vars →
      Prov (AtMode m1 (.var w) q1 l1 r1 :: Γ) (Reach s2 m2 (.var w) q2 l2 r2)) :
    Prov Γ (Reach (s1 || s2) m2 t q2 l2 r2) := by
  let allV := [40] ++ t.vars ++ q1.vars ++ l1.vars ++ r1.vars ++ q2.vars ++ l2.vars ++ r2.vars ++ Γ.flatMap Form.freeVars
  let w := freshVar allV
  have hbw : Below w allV := below_freshVar allV
  have hw40 : 40 ≤ w := Nat.le_of_lt (hbw 40 (by simp [allV]))
  have hw_clean : CleanTerm (.var w) := clean_var_hi hw40
  have hwΓ : FreshInCtx w Γ := below_freshInCtx (below_appendR hbw) (Nat.le_refl w)
  have hw_t : w ∉ t.vars := fun hm => Nat.lt_irrefl w (hbw w (by simp [allV, hm]))
  have hw_q1 : w ∉ q1.vars := fun hm => Nat.lt_irrefl w (hbw w (by simp [allV, hm]))
  have hw_l1 : w ∉ l1.vars := fun hm => Nat.lt_irrefl w (hbw w (by simp [allV, hm]))
  have hw_r1 : w ∉ r1.vars := fun hm => Nat.lt_irrefl w (hbw w (by simp [allV, hm]))
  have hw_q2 : w ∉ q2.vars := fun hm => Nat.lt_irrefl w (hbw w (by simp [allV, hm]))
  have hw_l2 : w ∉ l2.vars := fun hm => Nat.lt_irrefl w (hbw w (by simp [allV, hm]))
  have hw_r2 : w ∉ r2.vars := fun hm => Nat.lt_irrefl w (hbw w (by simp [allV, hm]))
  have h2w : Prov (AtMode m1 (.var w) q1 l1 r1 :: Γ) (Reach s2 m2 (.var w) q2 l2 r2) :=
    h2 w hw40 hwΓ hw_t hw_q1 hw_l1 hw_r1 hw_q2 hw_l2 hw_r2
  refine exE 37 h37Γ (not_mem_freeVars_ex_self 37 _) h1 ?_
  let Δ1 := Form.and (TimeRel s1 t (.var 37)) (AtMode m1 (.var 37) q1 l1 r1) :: Γ
  have hw_ctx : FreshInCtx w Δ1 :=
    freshInCtx_cons (not_mem_freeVars_and
      (not_mem_freeVars_timeRel hw_t (by simp [Term.vars]; omega))
      (not_mem_freeVars_atMode (by omega) (by simp [Term.vars]; omega) hw_q1 hw_l1 hw_r1)) hwΓ
  have hw_goal : w ∉ (Reach (s1 || s2) m2 t q2 l2 r2).freeVars :=
    not_mem_freeVars_reach (by omega) hw_t hw_q2 hw_l2 hw_r2
  have hexW : Prov Δ1 (.ex w (.eq (.var w) (.var 37))) := by
    have hs : (Form.eq (.var w) (.var 37)).subst w (.var 37) = .eq (.var 37) (.var 37) := by
      simp [Form.subst, Term.subst, show (37 : Nat) ≠ w by omega]
    exact exI_eq w (.var 37) _ _ trivial hs (eqRefl (.var 37))
  refine exE w hw_ctx hw_goal hexW ?_
  let Δ2 := Form.eq (.var w) (.var 37) :: Δ1
  have htw : Prov Δ2 (TimeRel s1 t (.var w)) :=
    timeRel_rwR t (eqSymm assumeHead) (andEL (weakHead assumeHead))
  have hAtW : Prov Δ2 (AtMode m1 (.var w) q1 l1 r1) := by
    have hsub := eqSubstCtx w (.var 37) (.var w) (AtMode m1 (.var w) q1 l1 r1)
      (safeSubst_atMode m1 w (.var 37) (.var w) q1 l1 r1 (by decide) (by decide) (by decide))
      (safeSubst_atMode m1 w (.var w) (.var w) q1 l1 r1 hw_clean.1 hw_clean.2.2.2.2.2.1 hw_clean.2.2.2.2.2.2.1)
      (eqSymm assumeHead)
      (by
        have heq : (AtMode m1 (.var w) q1 l1 r1).subst w (.var 37) = AtMode m1 (.var 37) q1 l1 r1 := by
          rw [subst_atMode m1 w (.var 37) (.var w) q1 l1 r1 (by omega) (by omega) (by omega)]
          simp only [Term.subst, ite_true,
            term_subst_of_not_free q1 w (.var 37) hw_q1,
            term_subst_of_not_free l1 w (.var 37) hw_l1,
            term_subst_of_not_free r1 w (.var 37) hw_r1]
        rw [heq]; exact (andER (weakHead (h := .eq (.var w) (.var 37)) (assumeHead (Γ := Γ))) : Prov Δ2 _) )
    rwa [form_subst_var_self] at hsub
  have hReachW : Prov Δ2 (Reach s2 m2 (.var w) q2 l2 r2) :=
    cut hAtW (weakSub (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | hm
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))) h2w)
  -- Drop the `37`-bearing hypotheses before unpacking the inner `37`!
  have hDrop : Prov (TimeRel s1 t (.var w) :: Reach s2 m2 (.var w) q2 l2 r2 :: Γ)
      (Reach (s1 || s2) m2 t q2 l2 r2) := by
    refine exE 37
      (freshInCtx_cons (not_mem_freeVars_timeRel ht.2.2.2.2.2.2.2 (by simp [Term.vars]; omega))
        (freshInCtx_cons (not_mem_freeVars_ex_self 37 _) h37Γ))
      (not_mem_freeVars_ex_self 37 _) (weakHead assumeHead) ?_
    exact exI_self 37 _ (andI (timeRel_trans (weakHead assumeHead) (andEL assumeHead)) (andER assumeHead))
  exact cut hReachW (cut (weakHead htw) (weakSub (fun f hf => by
    rcases List.mem_cons.mp hf with rfl | hf1
    · exact List.mem_cons_self
    · rcases List.mem_cons.mp hf1 with rfl | hf2
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hf2)))) hDrop))

theorem reach_congr {Γ : List Form} {strict isL : Bool} {t t' q q' l l' r r' : Term}
    (h37Γ : FreshInCtx 37 Γ) (ht' : CleanTerm t')
    (hq : CleanTerm q) (hq' : CleanTerm q')
    (hl : CleanTerm l) (hl' : CleanTerm l')
    (hr : CleanTerm r) (hr' : CleanTerm r')
    (et : Prov Γ (.eq t t')) (eq : Prov Γ (.eq q q'))
    (el : Prov Γ (.eq l l')) (er : Prov Γ (.eq r r'))
    (h : Prov Γ (Reach strict isL t q l r)) : Prov Γ (Reach strict isL t' q' l' r') := by
  have htRw : Prov Γ (Reach strict isL t' q l r) :=
    exE 37 h37Γ (not_mem_freeVars_ex_self 37 _) h
      (exI_self 37 _ (andI (timeRel_rwL (.var 37) (weakHead et) (andEL assumeHead)) (andER assumeHead)))
  have hRes := reach_trans (s2 := false) h37Γ ht' htRw
    (fun w hw40 _ _ _ _ _ _ _ _ =>
      reach_refl (clean_var_hi hw40) hq' hl' hr'
        (atMode_congr (clean_var_hi hw40) (clean_var_hi hw40) hq hq' hl hl' hr hr'
          (eqRefl (.var w)) (weakHead eq) (weakHead el) (weakHead er) assumeHead))
  simpa [Bool.or_false] using hRes

/-- Chain `Reach s1 m1` with a universally quantified macro step `∀ tVar, AtMode m1 → Reach s2 m2`. -/
theorem reach_all_trans {Γ : List Form} {s1 s2 m1 m2 : Bool} (tVar : Nat)
    {t q1 l1 r1 q2 l2 r2 : Term}
    (htVar : CleanTerm (.var tVar)) (htVar12 : 12 ≤ tVar)
    (htVar_q1 : tVar ∉ q1.vars) (htVar_l1 : tVar ∉ l1.vars) (htVar_r1 : tVar ∉ r1.vars)
    (htVar_q2 : tVar ∉ q2.vars) (htVar_l2 : tVar ∉ l2.vars) (htVar_r2 : tVar ∉ r2.vars)
    (h37Γ : FreshInCtx 37 Γ) (ht : CleanTerm t)
    (h1 : Prov Γ (Reach s1 m1 t q1 l1 r1))
    (h2 : Prov Γ (.all tVar (.imp (AtMode m1 (.var tVar) q1 l1 r1)
                                  (Reach s2 m2 (.var tVar) q2 l2 r2)))) :
    Prov Γ (Reach (s1 || s2) m2 t q2 l2 r2) := by
  refine reach_trans h37Γ ht h1 (fun w hw40 _ _ _ _ _ _ _ _ => ?_)
  have hw_clean : CleanTerm (.var w) := clean_var_hi hw40
  have hInst : Prov (AtMode m1 (.var w) q1 l1 r1 :: Γ)
      ((Form.imp (AtMode m1 (.var tVar) q1 l1 r1) (Reach s2 m2 (.var tVar) q2 l2 r2)).subst tVar (.var w)) :=
    allE tVar (.var w)
      (.imp (AtMode m1 (.var tVar) q1 l1 r1) (Reach s2 m2 (.var tVar) q2 l2 r2))
      ⟨safeSubst_atMode m1 tVar (.var w) (.var tVar) q1 l1 r1 hw_clean.1 hw_clean.2.2.2.2.2.1 hw_clean.2.2.2.2.2.2.1,
       safeSubst_reach s2 m2 tVar (.var w) (.var tVar) q2 l2 r2 hw_clean.1 hw_clean.2.2.2.2.2.1 hw_clean.2.2.2.2.2.2.1 hw_clean.2.2.2.2.2.2.2⟩
      (weakHead h2)
  rw [show (Form.imp (AtMode m1 (.var tVar) q1 l1 r1) (Reach s2 m2 (.var tVar) q2 l2 r2)).subst tVar (.var w) =
      .imp (AtMode m1 (.var w) q1 l1 r1) (Reach s2 m2 (.var w) q2 l2 r2) by
    simp only [Form.subst]
    rw [subst_atMode m1 tVar (.var w) (.var tVar) q1 l1 r1 htVar12
          (by intro h; exact htVar.2.2.2.2.2.1 (by simp [Term.vars, h]))
          (by intro h; exact htVar.2.2.2.2.2.2.1 (by simp [Term.vars, h])),
        subst_reach s2 m2 tVar (.var w) (.var tVar) q2 l2 r2 htVar12
          (by intro h; exact htVar.2.2.2.2.2.1 (by simp [Term.vars, h]))
          (by intro h; exact htVar.2.2.2.2.2.2.1 (by simp [Term.vars, h]))
          (by intro h; exact htVar.2.2.2.2.2.2.2 (by simp [Term.vars, h]))]
    simp only [Term.subst, ite_true,
      term_subst_of_not_free q1 tVar (.var w) htVar_q1,
      term_subst_of_not_free l1 tVar (.var w) htVar_l1,
      term_subst_of_not_free r1 tVar (.var w) htVar_r1,
      term_subst_of_not_free q2 tVar (.var w) htVar_q2,
      term_subst_of_not_free l2 tVar (.var w) htVar_l2,
      term_subst_of_not_free r2 tVar (.var w) htVar_r2]] at hInst
  exact impE hInst assumeHead

/-! ## 6. Mode Conversions (`L ↔ R`) and Single-Step `Reach` Combinators -/

theorem lt_num_of_lt {Γ : List Form} {a b : Nat} (h : a < b) : Prov Γ (.lt (.num a) (.num b)) := by
  induction b with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with hlt | rfl
    · exact ltTransCtx (ih hlt) (ltSuccSelf (.num k))
    · exact ltSuccSelf (.num a)

theorem reach_L_to_R_push7 {Γ : List Form} {s : Bool} {t q l r : Term} {d : Nat}
    (hd : d < 7) (h35Γ : FreshInCtx 35 Γ) (h36Γ : FreshInCtx 36 Γ) (h37Γ : FreshInCtx 37 Γ)
    (ht : CleanTerm t) (hq : CleanTerm q) (hl : CleanTerm l) (hr : CleanTerm r)
    (h : Prov Γ (Reach s true t q (push7 d l) r)) :
    Prov Γ (Reach s false t q l (push7 d r)) := by
  have hRes := reach_trans (s2 := false) h37Γ ht h
    (fun w hw40 _ _ _ _ _ _ _ _ => by
      have hw_clean := clean_var_hi hw40
      have h35' : FreshInCtx 35 (AtRowL (.var w) q (push7 d l) r :: Γ) :=
        freshInCtx_cons (not_mem_freeVars_atRowL (by omega) (by simp [Term.vars]; omega)
          hq.2.2.2.2.2.1 (not_mem_vars_push7 35 d l hl.2.2.2.2.2.1) hr.2.2.2.2.2.1) h35Γ
      have h36' : FreshInCtx 36 (AtRowL (.var w) q (push7 d l) r :: Γ) :=
        freshInCtx_cons (not_mem_freeVars_atRowL (by omega) (by simp [Term.vars]; omega)
          hq.2.2.2.2.2.2.1 (not_mem_vars_push7 36 d l hl.2.2.2.2.2.2.1) hr.2.2.2.2.2.2.1) h36Γ
      have hAt := atRowL_elim hw_clean hq hl hr (clean_num d) h35' h36' (lt_num_of_lt hd) assumeHead
      exact reachW_refl hw_clean hq hl (clean_push7 d hr) hAt)
  simpa [Bool.or_false] using hRes

theorem reach_L_to_R_zero {Γ : List Form} {s : Bool} {t q r : Term}
    (h35Γ : FreshInCtx 35 Γ) (h36Γ : FreshInCtx 36 Γ) (h37Γ : FreshInCtx 37 Γ)
    (ht : CleanTerm t) (hq : CleanTerm q) (hr : CleanTerm r)
    (h : Prov Γ (Reach s true t q .zero r)) :
    Prov Γ (Reach s false t q .zero (push7 dG r)) := by
  have hRes := reach_trans (s2 := false) h37Γ ht h
    (fun w hw40 _ _ _ _ _ _ _ _ => by
      have hw_clean := clean_var_hi hw40
      have h35' : FreshInCtx 35 (AtRowL (.var w) q .zero r :: Γ) :=
        freshInCtx_cons (not_mem_freeVars_atRowL (by omega) (by simp [Term.vars]; omega)
          hq.2.2.2.2.2.1 (by simp [Term.vars]) hr.2.2.2.2.2.1) h35Γ
      have h36' : FreshInCtx 36 (AtRowL (.var w) q .zero r :: Γ) :=
        freshInCtx_cons (not_mem_freeVars_atRowL (by omega) (by simp [Term.vars]; omega)
          hq.2.2.2.2.2.2.1 (by simp [Term.vars]) hr.2.2.2.2.2.2.1) h36Γ
      exact reachW_refl hw_clean hq clean_zero (clean_push7 dG hr)
        (atRowL_zero_to_atRow hw_clean hq hr h35' h36' assumeHead))
  simpa [Bool.or_false] using hRes

theorem reach_R_to_L_push7 {Γ : List Form} {s : Bool} {t q l r : Term} {d : Nat}
    (hd : d < 7) (h37Γ : FreshInCtx 37 Γ) (ht : CleanTerm t)
    (hq : CleanTerm q) (hl : CleanTerm l) (hr : CleanTerm r)
    (h : Prov Γ (Reach s false t q l (push7 d r))) :
    Prov Γ (Reach s true t q (push7 d l) r) := by
  have hRes := reach_trans (s2 := false) h37Γ ht h
    (fun w hw40 _ _ _ _ _ _ _ _ => by
      have hw_clean := clean_var_hi hw40
      exact reachWL_refl hw_clean hq (clean_push7 d hl) hr
        (atRowL_intro hw_clean hq hl hr (clean_num d) (lt_num_of_lt hd) assumeHead))
  simpa [Bool.or_false] using hRes

theorem reach_R_to_L_zero {Γ : List Form} {s : Bool} {t q r : Term}
    (h37Γ : FreshInCtx 37 Γ) (ht : CleanTerm t) (hq : CleanTerm q) (hr : CleanTerm r)
    (h : Prov Γ (Reach s false t q .zero (push7 dG r))) :
    Prov Γ (Reach s true t q .zero r) := by
  have hRes := reach_trans (s2 := false) h37Γ ht h
    (fun w hw40 _ _ _ _ _ _ _ _ => by
      have hw_clean := clean_var_hi hw40
      exact reachWL_refl hw_clean hq clean_zero hr (atRow_to_atRowL_zero hw_clean hq hr assumeHead))
  simpa [Bool.or_false] using hRes

/-- Single right-step from `AtRow` → `ReachS`. -/
theorem reach_of_stepR {Γ : List Form} {q d q' w : Nat}
    (hArm : Derives (guardRightSpec q d q' w))
    {t l r : Term} (ht : CleanTerm t) (hl : CleanTerm l) (hr : CleanTerm r)
    (hTr : Prov Γ guardTrace) (hAt : Prov Γ (AtRow t (.num q) l (push7 d r))) :
    Prov Γ (ReachS t (.num q') (push7 w l) r) :=
  reachS_intro ht (clean_succ ht) (clean_num q') (clean_push7 w hl) hr (ltSuccSelf t)
    (stepR hArm ht hl hr hTr hAt)

/-- Single right-step on blank right tape (`r = 0`) from `AtRow` → `ReachS`. -/
theorem reach_of_stepR_blank {Γ : List Form} {q q' w : Nat}
    (hArm : Derives (guardRightSpec q dG q' w))
    {t l : Term} (ht : CleanTerm t) (hl : CleanTerm l)
    (hTr : Prov Γ guardTrace) (hAt : Prov Γ (AtRow t (.num q) l .zero)) :
    Prov Γ (ReachS t (.num q') (push7 w l) .zero) :=
  reachS_intro ht (clean_succ ht) (clean_num q') (clean_push7 w hl) clean_zero (ltSuccSelf t)
    (stepR_blank hArm ht hl hTr hAt)

/-- Single left-step from `AtRow` → `ReachSL`. -/
theorem reach_of_stepL {Γ : List Form} {q d q' w : Nat}
    (hArm : Derives (guardLeftSpec q d q' w))
    {t l r : Term} (ht : CleanTerm t) (hl : CleanTerm l) (hr : CleanTerm r)
    (h35Γ : FreshInCtx 35 Γ) (h36Γ : FreshInCtx 36 Γ)
    (hTr : Prov Γ guardTrace) (hAt : Prov Γ (AtRow t (.num q) l (push7 d r))) :
    Prov Γ (ReachSL t (.num q') l (push7 w r)) :=
  reachSL_intro ht (clean_succ ht) (clean_num q') hl (clean_push7 w hr) (ltSuccSelf t)
    (stepL_atL hArm ht hl hr h35Γ h36Γ hTr hAt)

/-- Single left-step on blank right tape (`r = 0`) from `AtRow` → `ReachSL`. -/
theorem reach_of_stepL_rblank {Γ : List Form} {q q' w : Nat}
    (hArm : Derives (guardLeftSpec q dG q' w))
    {t l : Term} (ht : CleanTerm t) (hl : CleanTerm l)
    (h35Γ : FreshInCtx 35 Γ) (h36Γ : FreshInCtx 36 Γ)
    (hTr : Prov Γ guardTrace) (hAt : Prov Γ (AtRow t (.num q) l .zero)) :
    Prov Γ (ReachSL t (.num q') l (push7 w .zero)) :=
  reachSL_intro ht (clean_succ ht) (clean_num q') hl (clean_push7 w clean_zero) (ltSuccSelf t)
    (stepL_rblank_atL hArm ht hl h35Γ h36Γ hTr hAt)

/-- Chain `Reach s false` with one right-moving arm → `ReachS`. -/
theorem reach_then_stepR {Γ : List Form} {s : Bool} {q d q' w : Nat}
    (hArm : Derives (guardRightSpec q d q' w))
    {t l r : Term} (h37Γ : FreshInCtx 37 Γ)
    (ht : CleanTerm t) (hl : CleanTerm l) (hr : CleanTerm r)
    (hTr : Prov Γ guardTrace)
    (h : Prov Γ (Reach s false t (.num q) l (push7 d r))) :
    Prov Γ (ReachS t (.num q') (push7 w l) r) := by
  have hRes := reach_trans (s2 := true) h37Γ ht h (fun v hv40 _ _ _ _ _ _ _ _ =>
      reach_of_stepR hArm (clean_var_hi hv40) hl hr (weakHead hTr) assumeHead)
  simpa [Bool.or_true] using hRes

/-- Chain `Reach s false` (blank right tape) with one right-moving arm → `ReachS`. -/
theorem reach_then_stepR_blank {Γ : List Form} {s : Bool} {q q' w : Nat}
    (hArm : Derives (guardRightSpec q dG q' w))
    {t l : Term} (h37Γ : FreshInCtx 37 Γ)
    (ht : CleanTerm t) (hl : CleanTerm l)
    (hTr : Prov Γ guardTrace)
    (h : Prov Γ (Reach s false t (.num q) l .zero)) :
    Prov Γ (ReachS t (.num q') (push7 w l) .zero) := by
  have hRes := reach_trans (s2 := true) h37Γ ht h (fun v hv40 _ _ _ _ _ _ _ _ =>
      reach_of_stepR_blank hArm (clean_var_hi hv40) hl (weakHead hTr) assumeHead)
  simpa [Bool.or_true] using hRes

/-- Chain `Reach s false` with one left-moving arm → `ReachSL`. -/
theorem reach_then_stepL {Γ : List Form} {s : Bool} {q d q' w : Nat}
    (hArm : Derives (guardLeftSpec q d q' w))
    {t l r : Term} (h35Γ : FreshInCtx 35 Γ) (h36Γ : FreshInCtx 36 Γ) (h37Γ : FreshInCtx 37 Γ)
    (ht : CleanTerm t) (hl : CleanTerm l) (hr : CleanTerm r)
    (hTr : Prov Γ guardTrace)
    (h : Prov Γ (Reach s false t (.num q) l (push7 d r))) :
    Prov Γ (ReachSL t (.num q') l (push7 w r)) := by
  have hRes := reach_trans (s2 := true) h37Γ ht h (fun v hv40 _ _ _ _ _ _ _ _ =>
      reach_of_stepL hArm (clean_var_hi hv40) hl hr
        (freshInCtx_cons (not_mem_freeVars_atRow (by omega) (by simp [Term.vars]; omega)
          (not_mem_vars_num 35 q) hl.2.2.2.2.2.1 (not_mem_vars_push7 35 d r hr.2.2.2.2.2.1)) h35Γ)
        (freshInCtx_cons (not_mem_freeVars_atRow (by omega) (by simp [Term.vars]; omega)
          (not_mem_vars_num 36 q) hl.2.2.2.2.2.2.1 (not_mem_vars_push7 36 d r hr.2.2.2.2.2.2.1)) h36Γ)
        (weakHead hTr) assumeHead)
  simpa [Bool.or_true] using hRes

/-- Chain `Reach s false` (blank right tape) with one left-moving arm → `ReachSL`. -/
theorem reach_then_stepL_rblank {Γ : List Form} {s : Bool} {q q' w : Nat}
    (hArm : Derives (guardLeftSpec q dG q' w))
    {t l : Term} (h35Γ : FreshInCtx 35 Γ) (h36Γ : FreshInCtx 36 Γ) (h37Γ : FreshInCtx 37 Γ)
    (ht : CleanTerm t) (hl : CleanTerm l)
    (hTr : Prov Γ guardTrace)
    (h : Prov Γ (Reach s false t (.num q) l .zero)) :
    Prov Γ (ReachSL t (.num q') l (push7 w .zero)) := by
  have hRes := reach_trans (s2 := true) h37Γ ht h (fun v hv40 _ _ _ _ _ _ _ _ =>
      reach_of_stepL_rblank hArm (clean_var_hi hv40) hl
        (freshInCtx_cons (not_mem_freeVars_atRow (by omega) (by simp [Term.vars]; omega)
          (not_mem_vars_num 35 q) hl.2.2.2.2.2.1 (by simp [Term.vars])) h35Γ)
        (freshInCtx_cons (not_mem_freeVars_atRow (by omega) (by simp [Term.vars]; omega)
          (not_mem_vars_num 36 q) hl.2.2.2.2.2.2.1 (by simp [Term.vars])) h36Γ)
        (weakHead hTr) assumeHead)
  simpa [Bool.or_true] using hRes

/-! ## 7. Radix-7 Datatype Lemmas, `CleanTerm` for Pairing, and `inputCell` Functionality -/

theorem clean_pairT {a b : Term} (ha : CleanTerm a) (hb : CleanTerm b) : CleanTerm (pairT a b) := by
  have hp := fun u (h1 : u ∉ a.vars) (h2 : u ∉ b.vars) => not_mem_pairT_vars h1 h2
  exact ⟨hp _ ha.1 hb.1, hp _ ha.2.1 hb.2.1, hp _ ha.2.2.1 hb.2.2.1, hp _ ha.2.2.2.1 hb.2.2.2.1,
         hp _ ha.2.2.2.2.1 hb.2.2.2.2.1, hp _ ha.2.2.2.2.2.1 hb.2.2.2.2.2.1,
         hp _ ha.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.1, hp _ ha.2.2.2.2.2.2.2 hb.2.2.2.2.2.2.2⟩

theorem clean_consT {h t : Term} (hh : CleanTerm h) (ht : CleanTerm t) : CleanTerm (consT h t) :=
  clean_pairT (clean_succ hh) (clean_succ ht)

theorem num_ne_of_ne {Γ : List Form} {a b : Nat} (hne : a ≠ b) :
    Prov Γ (.neg (.eq (.num a) (.num b))) := by
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact negI (negE (ltIrrefl (.num b)) (ltRwL (.num b) assumeHead (lt_num_of_lt hlt)))
  · exact negI (negE (ltIrrefl (.num a)) (ltRwL (.num a) (eqSymm assumeHead) (lt_num_of_lt hgt)))

theorem mul_radix_eq_push7_dG {Γ : List Form} (t : Term) :
    Prov Γ (.eq (.mul radix t) (push7 dG t)) :=
  eqSymm (zeroAdd (.mul radix t))

theorem tail_le_mul_radix {Γ : List Form} (t : Term) :
    Prov Γ (.le t (.mul radix t)) := by
  have h1 : Prov Γ (.eq (.mul t radix) (.add (.mul t (.num 6)) t)) := mulSucc t (.num 6)
  have h2 : Prov Γ (.eq (.mul radix t) (.add t (.mul t (.num 6)))) :=
    eqTrans (mulComm radix t) (eqTrans h1 (addComm (.mul t (.num 6)) t))
  exact leRwR t (eqSymm h2) (leftLeAdd t (.mul t (.num 6)))

theorem tail_lt_push7T {Γ : List Form} {d t : Term}
    (hd : Prov Γ (.lt .zero d)) : Prov Γ (.lt t (push7T d t)) := by
  have h1 : Prov Γ (.lt (.add (.mul radix t) .zero) (.add (.mul radix t) d)) :=
    addLtAddL (.mul radix t) hd
  have h2 : Prov Γ (.lt (.mul radix t) (push7T d t)) :=
    ltRwL (push7T d t) (addZero (.mul radix t)) (ltRwR (.add (.mul radix t) .zero) (addComm (.mul radix t) d) h1)
  exact leLtTransCtx (tail_le_mul_radix t) h2

theorem tail_lt_push7 {Γ : List Form} {d : Nat} (hd : 0 < d) (t : Term) :
    Prov Γ (.lt t (push7 d t)) :=
  tail_lt_push7T (lt_num_of_lt hd)

theorem push7T_ne_zero {Γ : List Form} {d t : Term}
    (hd : Prov Γ (.lt .zero d)) : Prov Γ (.neg (.eq (push7T d t) .zero)) := by
  have hpos : Prov Γ (.lt .zero (push7T d t)) :=
    leLtTransCtx (zeroLe t) (tail_lt_push7T hd)
  exact negI (negE (ltIrrefl .zero) (ltRwR .zero assumeHead (weakHead hpos)))

theorem push7_ne_zero {Γ : List Form} {d : Nat} (hd : 0 < d) (t : Term) :
    Prov Γ (.neg (.eq (push7 d t) .zero)) :=
  push7T_ne_zero (lt_num_of_lt hd)

theorem push7_inj_same {Γ : List Form} {d : Nat} (hd : d < 7) {a b : Term}
    (h : Prov Γ (.eq (push7 d a) (push7 d b))) : Prov Γ (.eq a b) :=
  andER (push7T_inj (lt_num_of_lt hd) (lt_num_of_lt hd) h)

theorem push7_disj {Γ : List Form} {d1 d2 : Nat} (h1 : d1 < 7) (h2 : d2 < 7) (hne : d1 ≠ d2)
    {a b : Term} : Prov Γ (.neg (.eq (push7 d1 a) (push7 d2 b))) :=
  negI (negE (num_ne_of_ne hne) (andEL (push7T_inj (lt_num_of_lt h1) (lt_num_of_lt h2) assumeHead)))

theorem inputCell_unique {Γ : List Form} {i a b : Term}
    (hi : 11 ∉ i.vars) (ha : 11 ∉ a.vars) (hb : 11 ∉ b.vars)
    (h1 : Prov Γ (inputCell i a)) (h2 : Prov Γ (inputCell i b)) :
    Prov Γ (.eq a b) :=
  impE (ofDerives (TMLibPA.TraceBeta.stock_beta_functional (.var 24) (.var 25) i a b
    (by decide) (by decide) hi ha hb)) (andI h1 h2)

#print axioms radix7_decomp
#print axioms stepR
#print axioms stepL_atL
#print axioms reach_trans
#print axioms reach_all_trans
#print axioms reach_then_stepR
#print axioms reach_then_stepL
#print axioms tail_lt_push7
#print axioms push7_disj
#print axioms inputCell_unique

end Stair28ToHardy.GuardStepPA
