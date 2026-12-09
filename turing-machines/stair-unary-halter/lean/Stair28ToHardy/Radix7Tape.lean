import Stair28.SeededUnaryPA
import TMLibPA.LineArmProof
import TMLibPA.LineArmLeft
import TMLibPA.TraceBoundary

/-!
# Radix-7 Tape Transition Library for `SeededUnaryEntry.guard`

Proves once-and-for-all, inside `BeeperPA.Spec.PA`, all 29 non-halting transitions
and the exact non-halting progress law (`t ≤ T → t < T`) of the original 6-state,
6-symbol, 30-arm guarded unary Turing machine `Stair28.SeededUnaryEntry.guard`.

Depends ONLY on the pinned `clean-pa-conpa/deps/MANIFEST.tsv` modules.
Every transition is exported as a closed universal theorem over the trace registers,
so downstream macro-step proofs (`GuardSimulationPA.lean`) instantiate them at
arbitrary terms avoiding only the internal β-slot binder `11`.
-/
namespace Stair28ToHardy.Radix7Tape

open BeeperPA.Spec.PA BeeperPA.PAControls
open TMLibPA.Trace3 TMLibPA.TraceSlots TMLibPA.TraceWitness TMLibPA.TraceBoundary
open TMLibPA.TraceInduction TMLibPA.TraceBeta TMLibPA.TraceOrder TMLibPA.TraceFinite
open TMLibPA.TraceRadixArithmetic TMLibPA.TraceArithmetic TMLibPA.TraceQuotient
open TMLibPA.LineArmProof TMLibPA.LineArmLeft
open Stair28.SeededUnaryEntry
set_option autoImplicit false
set_option maxHeartbeats 2000000

/-! ## 1. Exact Machine Parameters and Radix-7 Codes -/

abbrev radix : Term := .num 7

/-- State codes (`stateCode (some q) = q + 1`, `stateCode none = 0`). -/
abbrev qHalt : Nat := 0
abbrev qFETCH : Nat := 1
abbrev qSHELF : Nat := 2
abbrev qSTRIP : Nat := 3
abbrev qFX : Nat := 4
abbrev qFU : Nat := 5
abbrev qRESTORE : Nat := 6

/-- Ink codes (`inkCode 0 0 = 0`, `inkCode 0 a = a + 1` for `a ≠ 0`). -/
abbrev dG : Nat := 0
abbrev dX : Nat := 2
abbrev dE : Nat := 3
abbrev dO : Nat := 4
abbrev dP : Nat := 5
abbrev dB : Nat := 6

def push7 (d : Nat) (t : Term) : Term := .add (.num d) (.mul radix t)
def push7T (d t : Term) : Term := .add d (.mul radix t)

structure Triplet where
  q : Term
  l : Term
  r : Term

/-- Physical row values at trace time `atTime` from the six-register β-history `(2,3), (4,5), (6,7)`. -/
def row (atTime : Term) (x : Triplet) : Form :=
  .and (TMLibPA.Trace3Seed.slot 2 3 atTime x.q).toForm
    (.and (TMLibPA.Trace3Seed.slot 4 5 atTime x.l).toForm
      (TMLibPA.Trace3Seed.slot 6 7 atTime x.r).toForm)

def raw (postward : Bool) (x : Triplet) : Form :=
  if postward then
    .and (.eq qPost x.q) (.and (.eq lPost x.l) (.eq rPost x.r))
  else
    .and (.eq qPre x.q) (.and (.eq lPre x.l) (.eq rPre x.r))

def edge (act : PosForm) (t : Term) : Form :=
  (TMLibPA.Trace3Seed.withRow pre t
    (TMLibPA.Trace3Seed.withRow post (.succ t) act)).toForm

def eventDispatch (p : PosForm) : PosForm :=
  match p with
  | .bEx _ _ (.bEx _ _ (.and _ body)) => body
  | _ => .bot

def eventShape (base : Term) (body : PosForm) : PosForm :=
  .bEx 22 (.succ rPre) (.bEx 23 base
    (.and (.eq rPre (.add dRad (.mul base qRad))) body))

def guardStep : PosForm := TMLibPA.LineFormula.stepPos guard
def guardEvent : PosForm := TMLibPA.LineFormula.eventPos (TMLibPA.UnaryTrace.observeHalt guard)
def guardDispatch : PosForm := extractDispatch guardStep
def guardEventDispatch : PosForm := eventDispatch guardEvent

def eventAtT : Form := (TMLibPA.Trace3Seed.withRow pre (.var 1) guardEvent).toForm
def guardTrace : Form := .and (lawful guardStep (.var 1)) eventAtT
def initAtZero : Form := rowAtZero (TMLibPA.UnaryTrace.init guard 1)

theorem haltFormula_eq :
    Stair28.SeededUnaryPA.haltFormula = registers (.and initAtZero guardTrace) := rfl

theorem guardStep_shape :
    guardStep = shape radix guardDispatch := rfl

theorem guardEvent_shape :
    guardEvent = eventShape radix guardEventDispatch := rfl

theorem seven_pos : Derives (.lt .zero radix) := num_lt (m := 0) (n := 7) (by decide)
theorem digit_lt_seven {d : Nat} (hd : d < 7) : Derives (.lt (.num d) radix) := num_lt hd

theorem zero_eq_push7_zero : Derives (.eq .zero (push7 0 .zero)) :=
  eq_symm (closed_term_eval (push7 0 .zero) (by decide))

/-! ## 2. Structural Free-Variable, SafeSubst, and Substitution Lemmas -/

theorem vars_num_eq : ∀ n : Nat, (Term.num n).vars = []
  | 0 => rfl
  | n + 1 => vars_num_eq n

theorem not_mem_vars_num (x n : Nat) : x ∉ (Term.num n).vars := by
  rw [vars_num_eq]; simp

theorem not_mem_vars_push7 (x d : Nat) (t : Term) (ht : x ∉ t.vars) :
    x ∉ (push7 d t).vars := by
  simp [push7, radix, Term.vars, vars_num_eq, ht]

theorem not_mem_vars_push7T (x : Nat) (d t : Term) (hd : x ∉ d.vars) (ht : x ∉ t.vars) :
    x ∉ (push7T d t).vars := by
  simp [push7T, radix, Term.vars, vars_num_eq, hd, ht]

theorem not_mem_freeVars_slot (u b c : Nat) (t v : Term)
    (hub : u ≠ b) (huc : u ≠ c) (hut : u ∉ t.vars) (huv : u ∉ v.vars) :
    u ∉ (TMLibPA.Trace3Seed.slot b c t v).toForm.freeVars := by
  simp [TMLibPA.Trace3Seed.slot, posBetaForm, PosForm.toForm, Form.bEx, Form.and, Form.ex,
    Form.freeVars, Term.vars, vars_num_eq, hub, huc, hut, huv]

theorem not_mem_freeVars_readSlot (u x b c : Nat) (t : Term)
    (hux : u ≠ x) (hub : u ≠ b) (huc : u ≠ c) (hut : u ∉ t.vars) :
    u ∉ (readSlot x b c t).freeVars :=
  not_mem_freeVars_slot u b c t (.var x) hub huc hut (by simp [Term.vars, hux])

theorem not_mem_freeVars_row (u : Nat) (t : Term) (tr : Triplet)
    (hlo : 8 ≤ u) (ht : u ∉ t.vars)
    (hq : u ∉ tr.q.vars) (hl : u ∉ tr.l.vars) (hr : u ∉ tr.r.vars) :
    u ∉ (row t tr).freeVars := by
  simp only [row, Form.and, Form.freeVars, List.mem_append, not_or]
  exact ⟨not_mem_freeVars_slot u 2 3 t tr.q (by omega) (by omega) ht hq,
    not_mem_freeVars_slot u 4 5 t tr.l (by omega) (by omega) ht hl,
    not_mem_freeVars_slot u 6 7 t tr.r (by omega) (by omega) ht hr⟩

theorem safeSubst_slot (x : Nat) (s : Term) (b c : Nat) (t v : Term)
    (h11 : 11 ∉ s.vars) :
    SafeSubst x s (TMLibPA.Trace3Seed.slot b c t v).toForm := by
  simp only [TMLibPA.Trace3Seed.slot, posBetaForm, PosForm.toForm, Form.bEx, Form.and, Form.ex,
    SafeSubst]
  refine ⟨trivial, ?_⟩
  by_cases h : 11 = x
  · exact Or.inl h
  · exact Or.inr ⟨h11, trivial, trivial⟩

theorem subst_slot (x : Nat) (s : Term) (b c : Nat) (t v : Term)
    (hxb : x ≠ b) (hxc : x ≠ c) (hx11 : x ≠ 11) :
    (TMLibPA.Trace3Seed.slot b c t v).toForm.subst x s =
      (TMLibPA.Trace3Seed.slot b c (t.subst x s) (v.subst x s)).toForm := by
  simp only [TMLibPA.Trace3Seed.slot, posBetaForm, PosForm.toForm, Form.bEx, Form.and, Form.ex,
    Form.subst, Term.subst, if_neg (Ne.symm hxb), if_neg (Ne.symm hxc),
    if_neg (Ne.symm hx11), term_subst_num]

theorem subst_readSlot_self (x b c : Nat) (t s : Term)
    (hxb : x ≠ b) (hxc : x ≠ c) (hx11 : x ≠ 11) (hxt : x ∉ t.vars) :
    (readSlot x b c t).subst x s = (TMLibPA.Trace3Seed.slot b c t s).toForm := by
  unfold readSlot
  rw [subst_slot x s b c t (.var x) hxb hxc hx11,
      term_subst_of_not_mem t x s hxt]
  simp [Term.subst]

theorem safeSubst_row (x : Nat) (s t : Term) (tr : Triplet) (h11 : 11 ∉ s.vars) :
    SafeSubst x s (row t tr) := by
  simp only [row, Form.and, SafeSubst]
  exact ⟨safeSubst_slot x s 2 3 t tr.q h11,
    safeSubst_slot x s 4 5 t tr.l h11,
    safeSubst_slot x s 6 7 t tr.r h11⟩

theorem subst_row (x : Nat) (s t : Term) (tr : Triplet) (hlo : 12 ≤ x) :
    (row t tr).subst x s =
      row (t.subst x s) ⟨tr.q.subst x s, tr.l.subst x s, tr.r.subst x s⟩ := by
  simp only [row, Form.and, Form.subst]
  rw [subst_slot x s 2 3 t tr.q (by omega) (by omega) (by omega),
      subst_slot x s 4 5 t tr.l (by omega) (by omega) (by omega),
      subst_slot x s 6 7 t tr.r (by omega) (by omega) (by omega)]

theorem lt_num_succ_split (x : Term) (n : Nat) :
    Derives (.imp (.lt x (.num (n + 1))) (.or (.lt x (.num n)) (.eq x (.num n)))) :=
  iff_mp (Derives.ltSucc x (.num n))

/-- Eliminate `x < 7` into the seven concrete numeral cases `x = 0, ..., 6`. -/
theorem elim_lt_seven (x : Term) (goal : Form)
    (c0 : Derives (.imp (.eq x (.num 0)) goal))
    (c1 : Derives (.imp (.eq x (.num 1)) goal))
    (c2 : Derives (.imp (.eq x (.num 2)) goal))
    (c3 : Derives (.imp (.eq x (.num 3)) goal))
    (c4 : Derives (.imp (.eq x (.num 4)) goal))
    (c5 : Derives (.imp (.eq x (.num 5)) goal))
    (c6 : Derives (.imp (.eq x (.num 6)) goal)) :
    Derives (.imp (.lt x (.num 7)) goal) := by
  have h0 : Derives (.imp (.lt x (.num 0)) goal) :=
    Derives.mp (ex_falso (.lt x .zero) goal) (.ltZero x)
  have h1 : Derives (.imp (.lt x (.num 1)) goal) :=
    imp_syl (lt_num_succ_split x 0) (or_elim h0 c0)
  have h2 : Derives (.imp (.lt x (.num 2)) goal) :=
    imp_syl (lt_num_succ_split x 1) (or_elim h1 c1)
  have h3 : Derives (.imp (.lt x (.num 3)) goal) :=
    imp_syl (lt_num_succ_split x 2) (or_elim h2 c2)
  have h4 : Derives (.imp (.lt x (.num 4)) goal) :=
    imp_syl (lt_num_succ_split x 3) (or_elim h3 c3)
  have h5 : Derives (.imp (.lt x (.num 5)) goal) :=
    imp_syl (lt_num_succ_split x 4) (or_elim h4 c4)
  have h6 : Derives (.imp (.lt x (.num 6)) goal) :=
    imp_syl (lt_num_succ_split x 5) (or_elim h5 c5)
  exact imp_syl (lt_num_succ_split x 6) (or_elim h6 c6)

/-! ## 3. Core Trace Lemmas (Frontier, Event Exclusion, Row Transport) -/

theorem step_at (act : PosForm) (t : Term)
    (s : SafeSubst 10 t (.imp (.lt (.var 10) clock) (edge act (.var 10))))
    (r : (Form.imp (.lt (.var 10) clock) (edge act (.var 10))).subst 10 t =
         .imp (.lt t clock) (edge act t)) :
    Derives (.imp (lawful act clock) (.imp (.lt t clock) (edge act t))) := by
  have a := Derives.allElim 10 t (.imp (.lt (.var 10) clock) (edge act (.var 10))) s
  rwa [r] at a

theorem before_terminal (t : Term) (live terminal : Nat)
    (apart : live ≠ terminal)
    (safe : SafeSubst 1 t (tag clock terminal))
    (relabel : (tag clock terminal).subst 1 t = tag t terminal)
    (f : 11 ∉ t.vars) :
    Derives (.imp (.and (tag t live) (tag clock terminal))
      (.imp (.lt t (.succ clock)) (.lt t clock))) := by
  let p := Form.and (tag t live) (tag clock terminal)
  let x := Form.eq t clock
  let y := Form.lt t clock
  have ref := restrict (tag clock terminal) 1 t safe
  rw [relabel] at ref
  let g := Form.and p x
  have same : Derives (.imp g (tag t terminal)) :=
    imp_mp_ctx (imp_syl (imp_syl (and_right _ _) (eq_symm_imp _ _)) ref)
      (imp_syl (and_left _ _) (and_right _ _))
  have neq : Derives (.imp g Form.bot) := by
    have both := and_ctx (imp_syl (and_left _ _) (and_left _ _)) same
    have funq := stock_beta_functional (.var 2) (.var 3) t (.num live) (.num terminal)
      (by decide) (by decide) f (not_mem_vars_num 11 live) (not_mem_vars_num 11 terminal)
    exact imp_mp_ctx (imp_syl (weaken _ (num_neq _ _ apart)) (ex_falso _ _)) (imp_syl both funq)
  have impossible : Derives (.imp x (.imp p y)) :=
    imp_swap (discharge_and (false_to neq y))
  have trivialCase : Derives (.imp y (.imp p y)) := discharge_and (and_left _ _)
  exact imp_swap (imp_syl (iff_mp (Derives.ltSucc t clock)) (or_elim trivialCase impossible))

theorem event_read_excluded (m tail : Term) (body : PosForm) (glyph : Nat)
    (pos : Derives (.lt .zero m)) (range : Derives (.lt (.num glyph) m))
    (free22 : 22 ∉ (Form.imp (rawSplitEq rPre m (.num glyph) tail) Form.bot).freeVars)
    (free23 : 23 ∉ (Form.imp (rawSplitEq rPre m (.num glyph) tail) Form.bot).freeVars)
    (safe : SafeSubst 23 (.num glyph) body.toForm)
    (checked : (effect Form.bot (body.subst 23 (.num glyph))).isSome = true) :
    Derives (.imp (rawSplitEq rPre m (.num glyph) tail)
      (.imp (eventShape m body).toForm Form.bot)) := by
  unfold eventShape
  apply ignoreBound 22 _ _ _ _ free22
  apply openBound 23 _ _ _ _ free23
  let rawEq := rawSplitEq rPre m dRad qRad
  let assumed := rawSplitEq rPre m (.num glyph) tail
  let ctx := Form.and (.and assumed (.lt dRad m)) (.and rawEq body.toForm)
  have source : Derives (.imp ctx (.and rawEq assumed)) :=
    and_ctx (imp_syl (and_right _ _) (and_left _ _)) (imp_syl (and_left _ _) (and_left _ _))
  have bounds : Derives (.imp ctx (.and (.lt dRad m) (.lt (.num glyph) m))) :=
    and_ctx (imp_syl (and_left _ _) (and_right _ _)) (weaken _ range)
  have alignedEq := imp_mp_ctx (imp_syl source (aligned _ _ _ _ _ _ pos)) bounds
  have eq : Derives (.imp ctx (.eq dRad (.num glyph))) := imp_syl alignedEq (and_left _ _)
  have haveBody : Derives (.imp ctx body.toForm) := imp_syl (and_right _ _) (and_right _ _)
  have spec := imp_mp_ctx (imp_syl eq (restrict body.toForm 23 (.num glyph) safe)) haveBody
  exact discharge_and (imp_syl spec (by simpa [PosForm.toForm_subst] using proved checked))

/-! ## 4. Generic Universal Raw Arm Builders (Right & Left) -/

/-- Closed universal specification of a right-moving arm `(q, d) ↦ (w, R, q')`. -/
def rightArmClosed (q d q' w : Nat) : Form :=
  .imp guardStep.toForm
    (.all 30 (.all 31
      (.imp (raw false ⟨.num q, .var 30, push7 d (.var 31)⟩)
            (raw true ⟨.num q', push7 w (.var 30), .var 31⟩))))

/-- Closed universal specification of a left-moving arm `(q, d) ↦ (w, L, q')`
    for any left neighbor digit `v32 < 7`. -/
def leftArmClosed (q d q' w : Nat) : Form :=
  .imp guardStep.toForm
    (.all 30 (.all 31 (.all 32
      (.imp (.lt (.var 32) radix)
        (.imp (raw false ⟨.num q, push7T (.var 32) (.var 30), push7 d (.var 31)⟩)
              (raw true ⟨.num q', .var 30, push7T (.var 32) (push7 w (.var 31))⟩))))))

theorem mk_right_arm (q d q' w : Nat) (hd : d < 7)
    (cert : RightCertificate radix (.var 31) guardDispatch q d q' w) :
    Derives (rightArmClosed q d q' w) := by
  have disp : Derives (.imp (knownRight radix q d (.var 31))
      (.imp guardStep.toForm (rightEffect radix q' w (.var 31)))) := by
    rw [guardStep_shape]
    exact right_dispatch radix (.var 31) guardDispatch q d q' w cert seven_pos (digit_lt_seven hd)
  let src := raw false ⟨.num q, .var 30, push7 d (.var 31)⟩
  let dst := raw true ⟨.num q', push7 w (.var 30), .var 31⟩
  let ctx := Form.and src guardStep.toForm
  have hKnown : Derives (.imp ctx (knownRight radix q d (.var 31))) :=
    and_ctx (imp_syl (and_left _ _) (and_left _ _))
      (imp_syl (and_left _ _) (imp_syl (and_right _ _) (and_right _ _)))
  have hEff : Derives (.imp ctx (rightEffect radix q' w (.var 31))) :=
    imp_mp_ctx (imp_syl hKnown disp) (and_right _ _)
  have hQ : Derives (.imp ctx (.eq qPost (.num q'))) := imp_syl hEff (and_left _ _)
  have hLraw : Derives (.imp ctx (.eq lPost (push7 w lPre))) :=
    imp_syl hEff (imp_syl (and_right _ _) (and_left _ _))
  have hR : Derives (.imp ctx (.eq rPost (.var 31))) :=
    imp_syl hEff (imp_syl (and_right _ _) (and_right _ _))
  have hLpre : Derives (.imp ctx (.eq lPre (.var 30))) :=
    imp_syl (and_left _ _) (imp_syl (and_right _ _) (and_left _ _))
  have hL : Derives (.imp ctx (.eq lPost (push7 w (.var 30)))) := by
    have rep := restrict (.eq lPost (push7 w lPre)) 13 (.var 30) trivial
    have hEq : (Form.eq lPost (push7 w lPre)).subst 13 (.var 30) =
        .eq lPost (push7 w (.var 30)) := by
      simp [Form.subst, Term.subst, lPost, lPre, push7, radix, term_subst_num]
    rw [hEq] at rep
    exact imp_mp_ctx (imp_syl hLpre rep) hLraw
  have body : Derives (.imp guardStep.toForm (.imp src dst)) :=
    imp_swap (discharge_and (and_ctx hQ (and_ctx hL hR)))
  have f30 : 30 ∉ guardStep.toForm.freeVars := by decide
  have f31 : 31 ∉ guardStep.toForm.freeVars := by decide
  exact all_ctx 30 f30 (all_ctx 31 f31 body)

private theorem left_arm_concrete (q d q' w lDig : Nat)
    (hl : lDig < 7) (hd : d < 7)
    (cert : Certificate radix (.var 30) (.var 31) guardDispatch q lDig d q' w) :
    Derives (.imp guardStep.toForm
      (.imp (raw false ⟨.num q, push7 lDig (.var 30), push7 d (.var 31)⟩)
            (raw true ⟨.num q', .var 30, push7 lDig (push7 w (.var 31))⟩))) := by
  have disp : Derives (.imp (known radix q lDig d (.var 30) (.var 31))
      (.imp guardStep.toForm (expected radix q' lDig w (.var 30) (.var 31)))) := by
    rw [guardStep_shape]
    exact left_dispatch radix (.var 30) (.var 31) guardDispatch q lDig d q' w cert
      seven_pos (digit_lt_seven hl) (digit_lt_seven hd)
  let src := raw false ⟨.num q, push7 lDig (.var 30), push7 d (.var 31)⟩
  let hK : Derives (.imp src (known radix q lDig d (.var 30) (.var 31))) :=
    and_ctx
      (and_ctx (and_left _ _) (imp_syl (and_right _ _) (and_right _ _)))
      (imp_syl (and_right _ _) (and_left _ _))
  exact imp_swap (imp_syl hK disp)

theorem mk_left_arm (q d q' w : Nat) (hd : d < 7)
    (c0 : Certificate radix (.var 30) (.var 31) guardDispatch q 0 d q' w)
    (c1 : Certificate radix (.var 30) (.var 31) guardDispatch q 1 d q' w)
    (c2 : Certificate radix (.var 30) (.var 31) guardDispatch q 2 d q' w)
    (c3 : Certificate radix (.var 30) (.var 31) guardDispatch q 3 d q' w)
    (c4 : Certificate radix (.var 30) (.var 31) guardDispatch q 4 d q' w)
    (c5 : Certificate radix (.var 30) (.var 31) guardDispatch q 5 d q' w)
    (c6 : Certificate radix (.var 30) (.var 31) guardDispatch q 6 d q' w) :
    Derives (leftArmClosed q d q' w) := by
  let goal := Form.imp guardStep.toForm
    (.imp (raw false ⟨.num q, push7T (.var 32) (.var 30), push7 d (.var 31)⟩)
          (raw true ⟨.num q', .var 30, push7T (.var 32) (push7 w (.var 31))⟩))
  have f32 : 32 ∉ guardStep.toForm.freeVars := by decide
  have mkCase : ∀ (lDig : Nat), lDig < 7 →
      Certificate radix (.var 30) (.var 31) guardDispatch q lDig d q' w →
      Derives (.imp (.eq (.var 32) (.num lDig)) goal) := fun lDig hl cert => by
    have base := left_arm_concrete q d q' w lDig hl hd cert
    have sub := Derives.eqSubst 32 (.num lDig) (.var 32) goal
      (safeSubst_of_vars_nil 32 (vars_num_eq lDig) goal)
      (safeSubst_var_self 32 goal)
    have hEq : goal.subst 32 (.num lDig) =
        .imp guardStep.toForm
          (.imp (raw false ⟨.num q, push7 lDig (.var 30), push7 d (.var 31)⟩)
                (raw true ⟨.num q', .var 30, push7 lDig (push7 w (.var 31))⟩)) := by
      simp [goal, Form.subst, form_subst_of_not_free 32 (.num lDig) guardStep.toForm f32,
        raw, Form.and, Term.subst, qPre, lPre, rPre, qPost, lPost, rPost,
        push7T, push7, radix, term_subst_num]
    have hSelf : goal.subst 32 (.var 32) = goal := form_subst_var_self _ _
    rw [hEq, hSelf] at sub
    exact imp_syl (eq_symm_imp _ _) (imp_mp_ctx sub (weaken _ base))
  have combined : Derives (.imp (.lt (.var 32) radix) goal) :=
    elim_lt_seven (.var 32) goal
      (mkCase 0 (by decide) c0) (mkCase 1 (by decide) c1)
      (mkCase 2 (by decide) c2) (mkCase 3 (by decide) c3)
      (mkCase 4 (by decide) c4) (mkCase 5 (by decide) c5)
      (mkCase 6 (by decide) c6)
  have body : Derives (.imp guardStep.toForm
      (.imp (.lt (.var 32) radix)
        (.imp (raw false ⟨.num q, push7T (.var 32) (.var 30), push7 d (.var 31)⟩)
              (raw true ⟨.num q', .var 30, push7T (.var 32) (push7 w (.var 31))⟩)))) :=
    imp_swap combined
  have f30 : 30 ∉ guardStep.toForm.freeVars := by decide
  have f31 : 31 ∉ guardStep.toForm.freeVars := by decide
  exact all_ctx 30 f30 (all_ctx 31 f31 (all_ctx 32 f32 body))

/-! ## 5. Non-Halting Progress from `guardEvent` (`t ≤ T → t < T`) -/

/-- `guardEvent` forces `qPre = 2` (`SHELF`). -/
theorem guardEvent_forces_q2 :
    Derives (.imp guardEvent.toForm (.eq qPre (.num qSHELF))) := by
  rw [guardEvent_shape]
  have inner : Derives (.imp (Form.and (.eq rPre (.add dRad (.mul radix qRad)))
      guardEventDispatch.toForm) (.eq qPre (.num qSHELF))) := by
    have h : (effect (.eq qPre (.num qSHELF)) guardEventDispatch).isSome = true := by decide
    exact imp_syl (and_right _ _) (proved h)
  have step : Derives (.imp Form.top (.imp (eventShape radix guardEventDispatch).toForm
      (.eq qPre (.num qSHELF)))) := by
    unfold eventShape
    apply ignoreBound 22 (.succ rPre) _ _ _ (by decide)
    apply ignoreBound 23 radix _ _ _ (by decide)
    exact weaken _ inner
  exact Derives.mp step (Derives.eqRefl .zero)

theorem eventAtT_forces_tag2 :
    Derives (.imp eventAtT (tag (.var 1) qSHELF)) :=
  with_tag_retained (.var 1) qSHELF guardEvent
    (by decide) (by decide) (by decide) (by decide) (by decide)
    guardEvent_forces_q2

/-- Any non-halting configuration at time `v33 ≤ v1` is strictly before `v1`. -/
def traceNotHalt (q d : Nat) : Form :=
  .imp eventAtT
    (.all 33 (.all 30 (.all 31
      (.imp (.lt (.var 33) (.succ (.var 1)))
        (.imp (row (.var 33) ⟨.num q, .var 30, push7 d (.var 31)⟩)
              (.lt (.var 33) (.var 1)))))))

theorem mk_not_halt_state (q d : Nat) (hne : q ≠ qSHELF) :
    Derives (traceNotHalt q d) := by
  have bt := before_terminal (.var 33) q qSHELF hne
    (safeSubst_slot 1 (.var 33) 2 3 clock (.num qSHELF) (by decide))
    (by
      unfold tag
      rw [subst_slot 1 (.var 33) 2 3 clock (.num qSHELF) (by decide) (by decide) (by decide)]
      simp [clock, Term.subst, term_subst_num])
    (by decide)
  let ctx := Form.and (.and eventAtT (.lt (.var 33) (.succ (.var 1))))
    (row (.var 33) ⟨.num q, .var 30, push7 d (.var 31)⟩)
  have hTagLive : Derives (.imp ctx (tag (.var 33) q)) :=
    imp_syl (and_right _ _) (and_left _ _)
  have hTagEnd : Derives (.imp ctx (tag (.var 1) qSHELF)) :=
    imp_syl (and_left _ _) (imp_syl (and_left _ _) eventAtT_forces_tag2)
  have hLe : Derives (.imp ctx (.lt (.var 33) (.succ (.var 1)))) :=
    imp_syl (and_left _ _) (and_right _ _)
  have hLt : Derives (.imp ctx (.lt (.var 33) (.var 1))) :=
    imp_mp_ctx (imp_syl (and_ctx hTagLive hTagEnd) bt) hLe
  have body : Derives (.imp eventAtT
      (.imp (.lt (.var 33) (.succ (.var 1)))
        (.imp (row (.var 33) ⟨.num q, .var 30, push7 d (.var 31)⟩)
              (.lt (.var 33) (.var 1))))) :=
    discharge_and (discharge_and hLt)
  have f33 : 33 ∉ eventAtT.freeVars := by decide
  have f30 : 30 ∉ eventAtT.freeVars := by decide
  have f31 : 31 ∉ eventAtT.freeVars := by decide
  exact all_ctx 33 f33 (all_ctx 30 f30 (all_ctx 31 f31 body))

/-- At `q = 2` (`SHELF`) with any non-blank digit `d ∈ {1..6}`, `guardEvent` is impossible,
    so `v33 ≤ v1` forces `v33 < v1`. -/
theorem mk_not_halt_q2_digit (d : Nat) (hd : d < 7)
    (checked : (effect Form.bot (guardEventDispatch.subst 23 (.num d))).isSome = true) :
    Derives (traceNotHalt qSHELF d) := by
  have f22 : 22 ∉ (Form.imp (rawSplitEq rPre radix (.num d) (.var 31)) Form.bot).freeVars := by
    simp [rawSplitEq, rPre, radix, Form.bot, Form.freeVars, Term.vars, vars_num_eq]
  have f23 : 23 ∉ (Form.imp (rawSplitEq rPre radix (.num d) (.var 31)) Form.bot).freeVars := by
    simp [rawSplitEq, rPre, radix, Form.bot, Form.freeVars, Term.vars, vars_num_eq]
  have excl : Derives (.imp (rawSplitEq rPre radix (.num d) (.var 31))
      (.imp guardEvent.toForm Form.bot)) := by
    rw [guardEvent_shape]
    exact event_read_excluded radix (.var 31) guardEventDispatch d
      seven_pos (digit_lt_seven hd) f22 f23
      (safeSubst_of_vars_nil 23 (vars_num_eq d) guardEventDispatch.toForm) checked
  -- Lift exclusion to `slot 6 7 (.var 1) (push7 d (.var 31)) → eventAtT → ⊥`
  have atT_bot : Derives (.imp (TMLibPA.Trace3Seed.slot 6 7 (.var 1) (push7 d (.var 31))).toForm
      (.imp eventAtT Form.bot)) := by
    unfold eventAtT
    have f12 : 12 ∉ (Form.imp (TMLibPA.Trace3Seed.slot 6 7 (.var 1) (push7 d (.var 31))).toForm Form.bot).freeVars := by
      simp only [Form.bot, Form.freeVars, List.mem_append, Term.vars, List.not_mem_nil, or_false]
      exact not_mem_freeVars_slot 12 6 7 (.var 1) (push7 d (.var 31))
        (by decide) (by decide) (by decide) (not_mem_vars_push7 12 d (.var 31) (by decide))
    have f13 : 13 ∉ (Form.imp (TMLibPA.Trace3Seed.slot 6 7 (.var 1) (push7 d (.var 31))).toForm Form.bot).freeVars := by
      simp only [Form.bot, Form.freeVars, List.mem_append, Term.vars, List.not_mem_nil, or_false]
      exact not_mem_freeVars_slot 13 6 7 (.var 1) (push7 d (.var 31))
        (by decide) (by decide) (by decide) (not_mem_vars_push7 13 d (.var 31) (by decide))
    have f14 : 14 ∉ (Form.imp (TMLibPA.Trace3Seed.slot 6 7 (.var 1) (push7 d (.var 31))).toForm Form.bot).freeVars := by
      simp only [Form.bot, Form.freeVars, List.mem_append, Term.vars, List.not_mem_nil, or_false]
      exact not_mem_freeVars_slot 14 6 7 (.var 1) (push7 d (.var 31))
        (by decide) (by decide) (by decide) (not_mem_vars_push7 14 d (.var 31) (by decide))
    apply open_ignored 12 2 3 (.var 1) _ _ _ f12
    apply open_ignored 13 4 5 (.var 1) _ _ _ f13
    apply open_slot 14 6 7 (.var 1) _ _ _ f14
    let g := Form.and (.and (TMLibPA.Trace3Seed.slot 6 7 (.var 1) (push7 d (.var 31))).toForm
      (readSlot 14 6 7 (.var 1))) guardEvent.toForm
    have hEqR : Derives (.imp g (rawSplitEq rPre radix (.num d) (.var 31))) :=
      imp_syl (and_ctx (imp_syl (and_left _ _) (and_right _ _)) (imp_syl (and_left _ _) (and_left _ _)))
        (stock_beta_functional (.var 6) (.var 7) (.var 1) rPre (push7 d (.var 31))
          (by decide) (by decide) (by decide) (by decide) (not_mem_vars_push7 11 d (.var 31) (by decide)))
    exact discharge_and (imp_mp_ctx (imp_syl hEqR excl) (and_right _ _))
  -- If `v33 = v1`, transport `slot 6 7 v33` to `slot 6 7 v1` and contradict `eventAtT`.
  let rSlot (t : Term) := (TMLibPA.Trace3Seed.slot 6 7 t (push7 d (.var 31))).toForm
  have hSub := Derives.eqSubst 33 (.var 33) (.var 1) (rSlot (.var 33))
    (safeSubst_slot 33 (.var 33) 6 7 (.var 33) (push7 d (.var 31)) (by decide))
    (safeSubst_slot 33 (.var 1) 6 7 (.var 33) (push7 d (.var 31)) (by decide))
  have hSelf : (rSlot (.var 33)).subst 33 (.var 33) = rSlot (.var 33) := form_subst_var_self _ _
  have hAt1 : (rSlot (.var 33)).subst 33 (.var 1) = rSlot (.var 1) := by
    dsimp only [rSlot]
    rw [subst_slot 33 (.var 1) 6 7 (.var 33) (push7 d (.var 31)) (by decide) (by decide) (by decide)]
    simp [Term.subst, push7, radix, term_subst_num]
  rw [hSelf, hAt1] at hSub
  let p := Form.and eventAtT (row (.var 33) ⟨.num qSHELF, .var 30, push7 d (.var 31)⟩)
  let eqCtx := Form.and p (.eq (.var 33) (.var 1))
  have hR33 : Derives (.imp eqCtx (rSlot (.var 33))) :=
    imp_syl (and_left _ _) (imp_syl (and_right _ _) (imp_syl (and_right _ _) (and_right _ _)))
  have hR1 : Derives (.imp eqCtx (rSlot (.var 1))) :=
    imp_mp_ctx (imp_syl (and_right _ _) hSub) hR33
  have hBot : Derives (.imp eqCtx Form.bot) :=
    imp_mp_ctx (imp_syl hR1 atT_bot) (imp_syl (and_left _ _) (and_left _ _))
  have impossible : Derives (.imp (.eq (.var 33) (.var 1)) (.imp p (.lt (.var 33) (.var 1)))) :=
    imp_swap (discharge_and (false_to hBot _))
  have trivialCase : Derives (.imp (.lt (.var 33) (.var 1)) (.imp p (.lt (.var 33) (.var 1)))) :=
    discharge_and (and_left _ _)
  have hComb : Derives (.imp (.lt (.var 33) (.succ (.var 1))) (.imp p (.lt (.var 33) (.var 1)))) :=
    imp_syl (iff_mp (Derives.ltSucc (.var 33) (.var 1))) (or_elim trivialCase impossible)
  let c := Form.and (.and eventAtT (.lt (.var 33) (.succ (.var 1))))
    (row (.var 33) ⟨.num qSHELF, .var 30, push7 d (.var 31)⟩)
  have hRes : Derives (.imp c (.lt (.var 33) (.var 1))) :=
    imp_mp_ctx (imp_syl (imp_syl (and_left _ _) (and_right _ _)) hComb)
      (and_ctx (imp_syl (and_left _ _) (and_left _ _)) (and_right _ _))
  have body : Derives (.imp eventAtT
      (.imp (.lt (.var 33) (.succ (.var 1)))
        (.imp (row (.var 33) ⟨.num qSHELF, .var 30, push7 d (.var 31)⟩)
              (.lt (.var 33) (.var 1))))) :=
    discharge_and (discharge_and hRes)
  have f33 : 33 ∉ eventAtT.freeVars := by decide
  have f30 : 30 ∉ eventAtT.freeVars := by decide
  have f31 : 31 ∉ eventAtT.freeVars := by decide
  exact all_ctx 33 f33 (all_ctx 30 f30 (all_ctx 31 f31 body))

/-! ## 6. Combined Closed Trace-Row Step Rules (`guardTrace ∧ t ≤ T ∧ row t → t < T ∧ row (t+1)`) -/

def guardRightSpec (q d q' w : Nat) : Form :=
  .imp guardTrace
    (.all 33 (.all 30 (.all 31
      (.imp (.lt (.var 33) (.succ (.var 1)))
        (.imp (row (.var 33) ⟨.num q, .var 30, push7 d (.var 31)⟩)
              (.and (.lt (.var 33) (.var 1))
                    (row (.succ (.var 33)) ⟨.num q', push7 w (.var 30), .var 31⟩)))))))

def guardLeftSpec (q d q' w : Nat) : Form :=
  .imp guardTrace
    (.all 33 (.all 30 (.all 31 (.all 32
      (.imp (.lt (.var 32) radix)
        (.imp (.lt (.var 33) (.succ (.var 1)))
          (.imp (row (.var 33) ⟨.num q, push7T (.var 32) (.var 30), push7 d (.var 31)⟩)
                (.and (.lt (.var 33) (.var 1))
                      (row (.succ (.var 33)) ⟨.num q', .var 30, push7T (.var 32) (push7 w (.var 31))⟩)))))))))

private theorem guardTrace_fresh (v : Nat) (hv : v ∈ [30, 31, 32, 33]) :
    v ∉ guardTrace.freeVars := by
  rcases List.mem_cons.mp hv with rfl | hv
  · decide
  · rcases List.mem_cons.mp hv with rfl | hv
    · decide
    · rcases List.mem_cons.mp hv with rfl | hv
      · decide
      · rcases List.mem_cons.mp hv with rfl | hv
        · decide
        · cases hv

/-- Generic row transport along an edge, parameterized by an arbitrary side guard `side`
    free of `{12, 13, 14, 16, 17, 18}`. -/
private theorem transport_with_side (side : Form) (x y : Triplet)
    (hx11 : 11 ∉ x.q.vars ∧ 11 ∉ x.l.vars ∧ 11 ∉ x.r.vars)
    (hy11 : 11 ∉ y.q.vars ∧ 11 ∉ y.l.vars ∧ 11 ∉ y.r.vars)
    (hClean : ∀ u ∈ [12, 13, 14, 16, 17, 18],
      u ∉ side.freeVars ∧ u ∉ x.q.vars ∧ u ∉ x.l.vars ∧ u ∉ x.r.vars ∧
      u ∉ y.q.vars ∧ u ∉ y.l.vars ∧ u ∉ y.r.vars)
    (eff : Derives (.imp side (.imp (raw false x) (.imp guardStep.toForm (raw true y))))) :
    Derives (.imp (.and side (row (.var 33) x))
      (.imp (edge guardStep (.var 33)) (row (.succ (.var 33)) y))) := by
  let preCond := Form.and side (row (.var 33) x)
  have hPreClean : ∀ u ∈ [12, 13, 14, 16, 17, 18],
      u ∉ preCond.freeVars ∧ u ∉ (row (.succ (.var 33)) y).freeVars := by
    intro u hu
    have hc := hClean u hu
    have hge8 : 8 ≤ u := by
      rcases List.mem_cons.mp hu with rfl | hu
      · decide
      · rcases List.mem_cons.mp hu with rfl | hu
        · decide
        · rcases List.mem_cons.mp hu with rfl | hu
          · decide
          · rcases List.mem_cons.mp hu with rfl | hu
            · decide
            · rcases List.mem_cons.mp hu with rfl | hu
              · decide
              · rcases List.mem_cons.mp hu with rfl | hu
                · decide
                · cases hu
    have hne33 : u ≠ 33 := by
      rcases List.mem_cons.mp hu with rfl | hu
      · decide
      · rcases List.mem_cons.mp hu with rfl | hu
        · decide
        · rcases List.mem_cons.mp hu with rfl | hu
          · decide
          · rcases List.mem_cons.mp hu with rfl | hu
            · decide
            · rcases List.mem_cons.mp hu with rfl | hu
              · decide
              · rcases List.mem_cons.mp hu with rfl | hu
                · decide
                · cases hu
    have hrx : u ∉ (row (.var 33) x).freeVars :=
      not_mem_freeVars_row u (.var 33) x hge8 (by simp [Term.vars, hne33]) hc.2.1 hc.2.2.1 hc.2.2.2.1
    have hry : u ∉ (row (.succ (.var 33)) y).freeVars :=
      not_mem_freeVars_row u (.succ (.var 33)) y hge8 (by simp [Term.vars, hne33])
        hc.2.2.2.2.1 hc.2.2.2.2.2.1 hc.2.2.2.2.2.2
    refine ⟨?_, hry⟩
    simp only [preCond, Form.and, Form.freeVars, List.mem_append, not_or]
    exact ⟨hc.1, hrx⟩
  have f12 : 12 ∉ (Form.imp preCond (row (.succ (.var 33)) y)).freeVars := by
    have h := hPreClean 12 (by decide)
    simp [Form.freeVars, h.1, h.2]
  have f13 : 13 ∉ (Form.imp (.and preCond (readSlot 12 2 3 (.var 33)))
      (row (.succ (.var 33)) y)).freeVars := by
    have h := hPreClean 13 (by decide)
    have hr12 := not_mem_freeVars_readSlot 13 12 2 3 (.var 33) (by decide) (by decide) (by decide) (by decide)
    simp [Form.and, Form.freeVars, h.1, h.2, hr12]
  have f14 : 14 ∉ (Form.imp (.and (.and preCond (readSlot 12 2 3 (.var 33)))
      (readSlot 13 4 5 (.var 33))) (row (.succ (.var 33)) y)).freeVars := by
    have h := hPreClean 14 (by decide)
    have hr12 := not_mem_freeVars_readSlot 14 12 2 3 (.var 33) (by decide) (by decide) (by decide) (by decide)
    have hr13 := not_mem_freeVars_readSlot 14 13 4 5 (.var 33) (by decide) (by decide) (by decide) (by decide)
    simp [Form.and, Form.freeVars, h.1, h.2, hr12, hr13]
  have f16 : 16 ∉ (Form.imp (.and (.and (.and preCond (readSlot 12 2 3 (.var 33)))
      (readSlot 13 4 5 (.var 33))) (readSlot 14 6 7 (.var 33)))
      (row (.succ (.var 33)) y)).freeVars := by
    have h := hPreClean 16 (by decide)
    have hr12 := not_mem_freeVars_readSlot 16 12 2 3 (.var 33) (by decide) (by decide) (by decide) (by decide)
    have hr13 := not_mem_freeVars_readSlot 16 13 4 5 (.var 33) (by decide) (by decide) (by decide) (by decide)
    have hr14 := not_mem_freeVars_readSlot 16 14 6 7 (.var 33) (by decide) (by decide) (by decide) (by decide)
    simp [Form.and, Form.freeVars, h.1, h.2, hr12, hr13, hr14]
  have f17 : 17 ∉ (Form.imp (.and (.and (.and (.and preCond (readSlot 12 2 3 (.var 33)))
      (readSlot 13 4 5 (.var 33))) (readSlot 14 6 7 (.var 33)))
      (readSlot 16 2 3 (.succ (.var 33)))) (row (.succ (.var 33)) y)).freeVars := by
    have h := hPreClean 17 (by decide)
    have hr12 := not_mem_freeVars_readSlot 17 12 2 3 (.var 33) (by decide) (by decide) (by decide) (by decide)
    have hr13 := not_mem_freeVars_readSlot 17 13 4 5 (.var 33) (by decide) (by decide) (by decide) (by decide)
    have hr14 := not_mem_freeVars_readSlot 17 14 6 7 (.var 33) (by decide) (by decide) (by decide) (by decide)
    have hr16 := not_mem_freeVars_readSlot 17 16 2 3 (.succ (.var 33)) (by decide) (by decide) (by decide) (by decide)
    simp [Form.and, Form.freeVars, h.1, h.2, hr12, hr13, hr14, hr16]
  have f18 : 18 ∉ (Form.imp (.and (.and (.and (.and (.and preCond (readSlot 12 2 3 (.var 33)))
      (readSlot 13 4 5 (.var 33))) (readSlot 14 6 7 (.var 33)))
      (readSlot 16 2 3 (.succ (.var 33)))) (readSlot 17 4 5 (.succ (.var 33))))
      (row (.succ (.var 33)) y)).freeVars := by
    have h := hPreClean 18 (by decide)
    have hr12 := not_mem_freeVars_readSlot 18 12 2 3 (.var 33) (by decide) (by decide) (by decide) (by decide)
    have hr13 := not_mem_freeVars_readSlot 18 13 4 5 (.var 33) (by decide) (by decide) (by decide) (by decide)
    have hr14 := not_mem_freeVars_readSlot 18 14 6 7 (.var 33) (by decide) (by decide) (by decide) (by decide)
    have hr16 := not_mem_freeVars_readSlot 18 16 2 3 (.succ (.var 33)) (by decide) (by decide) (by decide) (by decide)
    have hr17 := not_mem_freeVars_readSlot 18 17 4 5 (.succ (.var 33)) (by decide) (by decide) (by decide) (by decide)
    simp [Form.and, Form.freeVars, h.1, h.2, hr12, hr13, hr14, hr16, hr17]
  apply open_slot 12 2 3 (.var 33) _ _ _ f12
  apply open_slot 13 4 5 (.var 33) _ _ _ f13
  apply open_slot 14 6 7 (.var 33) _ _ _ f14
  apply open_slot 16 2 3 (.succ (.var 33)) _ _ _ f16
  apply open_slot 17 4 5 (.succ (.var 33)) _ _ _ f17
  apply open_slot 18 6 7 (.succ (.var 33)) _ _ _ f18
  let a := Form.and (.and (.and preCond (readSlot 12 2 3 (.var 33))) (readSlot 13 4 5 (.var 33)))
    (readSlot 14 6 7 (.var 33))
  let b := Form.and (.and (.and a (readSlot 16 2 3 (.succ (.var 33))))
    (readSlot 17 4 5 (.succ (.var 33)))) (readSlot 18 6 7 (.succ (.var 33)))
  let g := Form.and b guardStep.toForm
  have hA : Derives (.imp g a) :=
    imp_syl (imp_syl (imp_syl (and_left _ _) (and_left _ _)) (and_left _ _)) (and_left _ _)
  have hPre : Derives (.imp g preCond) :=
    imp_syl (imp_syl (imp_syl hA (and_left _ _)) (and_left _ _)) (and_left _ _)
  have hSide : Derives (.imp g side) := imp_syl hPre (and_left _ _)
  have hRow : Derives (.imp g (row (.var 33) x)) := imp_syl hPre (and_right _ _)
  have hR12 : Derives (.imp g (readSlot 12 2 3 (.var 33))) :=
    imp_syl (imp_syl (imp_syl hA (and_left _ _)) (and_left _ _)) (and_right _ _)
  have hR13 : Derives (.imp g (readSlot 13 4 5 (.var 33))) :=
    imp_syl (imp_syl hA (and_left _ _)) (and_right _ _)
  have hR14 : Derives (.imp g (readSlot 14 6 7 (.var 33))) := imp_syl hA (and_right _ _)
  have eqQ : Derives (.imp g (.eq qPre x.q)) :=
    imp_syl (and_ctx hR12 (imp_syl hRow (and_left _ _)))
      (stock_beta_functional (.var 2) (.var 3) (.var 33) qPre x.q
        (by decide) (by decide) (by decide) (by decide) hx11.1)
  have eqL : Derives (.imp g (.eq lPre x.l)) :=
    imp_syl (and_ctx hR13 (imp_syl hRow (imp_syl (and_right _ _) (and_left _ _))))
      (stock_beta_functional (.var 4) (.var 5) (.var 33) lPre x.l
        (by decide) (by decide) (by decide) (by decide) hx11.2.1)
  have eqR : Derives (.imp g (.eq rPre x.r)) :=
    imp_syl (and_ctx hR14 (imp_syl hRow (imp_syl (and_right _ _) (and_right _ _))))
      (stock_beta_functional (.var 6) (.var 7) (.var 33) rPre x.r
        (by decide) (by decide) (by decide) (by decide) hx11.2.2)
  have hPost : Derives (.imp g (raw true y)) :=
    imp_mp_ctx (imp_mp_ctx (imp_syl hSide eff) (and_ctx eqQ (and_ctx eqL eqR))) (and_right _ _)
  have hR16 : Derives (.imp g (readSlot 16 2 3 (.succ (.var 33)))) :=
    imp_syl (imp_syl (imp_syl (and_left _ _) (and_left _ _)) (and_left _ _)) (and_right _ _)
  have hR17 : Derives (.imp g (readSlot 17 4 5 (.succ (.var 33)))) :=
    imp_syl (imp_syl (and_left _ _) (and_left _ _)) (and_right _ _)
  have hR18 : Derives (.imp g (readSlot 18 6 7 (.succ (.var 33)))) :=
    imp_syl (and_left _ _) (and_right _ _)
  have repQ := restrict (readSlot 16 2 3 (.succ (.var 33))) 16 y.q
    (safeSubst_slot 16 y.q 2 3 (.succ (.var 33)) (.var 16) hy11.1)
  have repL := restrict (readSlot 17 4 5 (.succ (.var 33))) 17 y.l
    (safeSubst_slot 17 y.l 4 5 (.succ (.var 33)) (.var 17) hy11.2.1)
  have repR := restrict (readSlot 18 6 7 (.succ (.var 33))) 18 y.r
    (safeSubst_slot 18 y.r 6 7 (.succ (.var 33)) (.var 18) hy11.2.2)
  rw [subst_readSlot_self 16 2 3 (.succ (.var 33)) y.q (by decide) (by decide) (by decide) (by decide)] at repQ
  rw [subst_readSlot_self 17 4 5 (.succ (.var 33)) y.l (by decide) (by decide) (by decide) (by decide)] at repL
  rw [subst_readSlot_self 18 6 7 (.succ (.var 33)) y.r (by decide) (by decide) (by decide) (by decide)] at repR
  exact discharge_and (and_ctx
    (imp_mp_ctx (imp_syl (imp_syl hPost (and_left _ _)) repQ) hR16)
    (and_ctx
      (imp_mp_ctx (imp_syl (imp_syl hPost (imp_syl (and_right _ _) (and_left _ _))) repL) hR17)
      (imp_mp_ctx (imp_syl (imp_syl hPost (imp_syl (and_right _ _) (and_right _ _))) repR) hR18)))

theorem lift_right_spec (q d q' w : Nat)
    (hRaw : Derives (rightArmClosed q d q' w))
    (hNH : Derives (traceNotHalt q d)) :
    Derives (guardRightSpec q d q' w) := by
  let x : Triplet := ⟨.num q, .var 30, push7 d (.var 31)⟩
  let y : Triplet := ⟨.num q', push7 w (.var 30), .var 31⟩
  have h1 : Derives (.imp guardStep.toForm (.imp (raw false x) (raw true y))) := by
    have a := imp_syl hRaw (Derives.allElim 30 (.var 30) _ (safeSubst_var_self _ _))
    rw [form_subst_var_self] at a
    have b := imp_syl a (Derives.allElim 31 (.var 31) _ (safeSubst_var_self _ _))
    rwa [form_subst_var_self] at b
  have hTr0 := transport_with_side Form.top x y
    ⟨not_mem_vars_num 11 q, by simp [x, Term.vars], not_mem_vars_push7 11 d (.var 31) (by decide)⟩
    ⟨not_mem_vars_num 11 q', not_mem_vars_push7 11 w (.var 30) (by decide), by simp [y, Term.vars]⟩
    (fun u hu => by
      have hne30 : u ≠ 30 := by
        rcases List.mem_cons.mp hu with rfl | hu; · decide
        rcases List.mem_cons.mp hu with rfl | hu; · decide
        rcases List.mem_cons.mp hu with rfl | hu; · decide
        rcases List.mem_cons.mp hu with rfl | hu; · decide
        rcases List.mem_cons.mp hu with rfl | hu; · decide
        rcases List.mem_cons.mp hu with rfl | hu; · decide
        cases hu
      have hne31 : u ≠ 31 := by
        rcases List.mem_cons.mp hu with rfl | hu; · decide
        rcases List.mem_cons.mp hu with rfl | hu; · decide
        rcases List.mem_cons.mp hu with rfl | hu; · decide
        rcases List.mem_cons.mp hu with rfl | hu; · decide
        rcases List.mem_cons.mp hu with rfl | hu; · decide
        rcases List.mem_cons.mp hu with rfl | hu; · decide
        cases hu
      exact ⟨by simp [Form.top, Form.freeVars, Term.vars],
        not_mem_vars_num u q, by simp [x, Term.vars, hne30],
        not_mem_vars_push7 u d (.var 31) (by simp [Term.vars, hne31]),
        not_mem_vars_num u q', not_mem_vars_push7 u w (.var 30) (by simp [Term.vars, hne30]),
        by simp [y, Term.vars, hne31]⟩)
    (weaken Form.top (imp_swap h1))
  have hTr : Derives (.imp (row (.var 33) x) (.imp (edge guardStep (.var 33)) (row (.succ (.var 33)) y))) :=
    Derives.mp (discharge_and hTr0) (Derives.eqRefl .zero)
  have hStepAt : Derives (.imp (lawful guardStep (.var 1))
      (.imp (.lt (.var 33) (.var 1)) (edge guardStep (.var 33)))) :=
    step_at guardStep (.var 33) (by decide) (by decide)
  have hNHinst : Derives (.imp eventAtT
      (.imp (.lt (.var 33) (.succ (.var 1)))
        (.imp (row (.var 33) x) (.lt (.var 33) (.var 1))))) := by
    have a := imp_syl hNH (Derives.allElim 33 (.var 33) _ (safeSubst_var_self _ _))
    rw [form_subst_var_self] at a
    have b := imp_syl a (Derives.allElim 30 (.var 30) _ (safeSubst_var_self _ _))
    rw [form_subst_var_self] at b
    have c := imp_syl b (Derives.allElim 31 (.var 31) _ (safeSubst_var_self _ _))
    rwa [form_subst_var_self] at c
  let ctx := Form.and (.and guardTrace (.lt (.var 33) (.succ (.var 1)))) (row (.var 33) x)
  have hLaw : Derives (.imp ctx (lawful guardStep (.var 1))) :=
    imp_syl (and_left _ _) (imp_syl (and_left _ _) (and_left _ _))
  have hEv : Derives (.imp ctx eventAtT) :=
    imp_syl (and_left _ _) (imp_syl (and_left _ _) (and_right _ _))
  have hLe : Derives (.imp ctx (.lt (.var 33) (.succ (.var 1)))) :=
    imp_syl (and_left _ _) (and_right _ _)
  have hRow : Derives (.imp ctx (row (.var 33) x)) := and_right _ _
  have hLt : Derives (.imp ctx (.lt (.var 33) (.var 1))) :=
    imp_mp_ctx (imp_mp_ctx (imp_syl hEv hNHinst) hLe) hRow
  have hEdge : Derives (.imp ctx (edge guardStep (.var 33))) :=
    imp_mp_ctx (imp_syl hLaw hStepAt) hLt
  have hNext : Derives (.imp ctx (row (.succ (.var 33)) y)) :=
    imp_mp_ctx (imp_syl hRow hTr) hEdge
  have body := discharge_and (discharge_and (and_ctx hLt hNext))
  exact all_ctx 33 (guardTrace_fresh 33 (by decide))
    (all_ctx 30 (guardTrace_fresh 30 (by decide))
      (all_ctx 31 (guardTrace_fresh 31 (by decide)) body))

theorem lift_left_spec (q d q' w : Nat)
    (hRaw : Derives (leftArmClosed q d q' w))
    (hNH : Derives (traceNotHalt q d)) :
    Derives (guardLeftSpec q d q' w) := by
  let x : Triplet := ⟨.num q, push7T (.var 32) (.var 30), push7 d (.var 31)⟩
  let y : Triplet := ⟨.num q', .var 30, push7T (.var 32) (push7 w (.var 31))⟩
  have h1 : Derives (.imp guardStep.toForm
      (.imp (.lt (.var 32) radix) (.imp (raw false x) (raw true y)))) := by
    have a := imp_syl hRaw (Derives.allElim 30 (.var 30) _ (safeSubst_var_self _ _))
    rw [form_subst_var_self] at a
    have b := imp_syl a (Derives.allElim 31 (.var 31) _ (safeSubst_var_self _ _))
    rw [form_subst_var_self] at b
    have c := imp_syl b (Derives.allElim 32 (.var 32) _ (safeSubst_var_self _ _))
    rwa [form_subst_var_self] at c
  have eff' : Derives (.imp (.lt (.var 32) radix)
      (.imp (raw false x) (.imp guardStep.toForm (raw true y)))) := by
    let ctx := Form.and (.and (.lt (.var 32) radix) (raw false x)) guardStep.toForm
    have step : Derives (.imp ctx (raw true y)) :=
      imp_mp_ctx (imp_mp_ctx (imp_syl (and_right _ _) h1)
        (imp_syl (and_left _ _) (and_left _ _)))
        (imp_syl (and_left _ _) (and_right _ _))
    exact discharge_and (discharge_and step)
  have hTr0 := transport_with_side (.lt (.var 32) radix) x y
    ⟨not_mem_vars_num 11 q, not_mem_vars_push7T 11 (.var 32) (.var 30) (by decide) (by decide),
     not_mem_vars_push7 11 d (.var 31) (by decide)⟩
    ⟨not_mem_vars_num 11 q', by simp [y, Term.vars],
     not_mem_vars_push7T 11 (.var 32) (push7 w (.var 31)) (by decide)
       (not_mem_vars_push7 11 w (.var 31) (by decide))⟩
    (fun u hu => by
      have hne30 : u ≠ 30 := by
        rcases List.mem_cons.mp hu with rfl | hu; · decide
        rcases List.mem_cons.mp hu with rfl | hu; · decide
        rcases List.mem_cons.mp hu with rfl | hu; · decide
        rcases List.mem_cons.mp hu with rfl | hu; · decide
        rcases List.mem_cons.mp hu with rfl | hu; · decide
        rcases List.mem_cons.mp hu with rfl | hu; · decide
        cases hu
      have hne31 : u ≠ 31 := by
        rcases List.mem_cons.mp hu with rfl | hu; · decide
        rcases List.mem_cons.mp hu with rfl | hu; · decide
        rcases List.mem_cons.mp hu with rfl | hu; · decide
        rcases List.mem_cons.mp hu with rfl | hu; · decide
        rcases List.mem_cons.mp hu with rfl | hu; · decide
        rcases List.mem_cons.mp hu with rfl | hu; · decide
        cases hu
      have hne32 : u ≠ 32 := by
        rcases List.mem_cons.mp hu with rfl | hu; · decide
        rcases List.mem_cons.mp hu with rfl | hu; · decide
        rcases List.mem_cons.mp hu with rfl | hu; · decide
        rcases List.mem_cons.mp hu with rfl | hu; · decide
        rcases List.mem_cons.mp hu with rfl | hu; · decide
        rcases List.mem_cons.mp hu with rfl | hu; · decide
        cases hu
      exact ⟨by simp [Form.freeVars, Term.vars, radix, vars_num_eq, hne32],
        not_mem_vars_num u q,
        not_mem_vars_push7T u (.var 32) (.var 30) (by simp [Term.vars, hne32]) (by simp [Term.vars, hne30]),
        not_mem_vars_push7 u d (.var 31) (by simp [Term.vars, hne31]),
        not_mem_vars_num u q', by simp [y, Term.vars, hne30],
        not_mem_vars_push7T u (.var 32) (push7 w (.var 31)) (by simp [Term.vars, hne32])
          (not_mem_vars_push7 u w (.var 31) (by simp [Term.vars, hne31]))⟩)
    eff'
  have hTr : Derives (.imp (.lt (.var 32) radix)
      (.imp (row (.var 33) x) (.imp (edge guardStep (.var 33)) (row (.succ (.var 33)) y)))) :=
    discharge_and hTr0
  have hStepAt : Derives (.imp (lawful guardStep (.var 1))
      (.imp (.lt (.var 33) (.var 1)) (edge guardStep (.var 33)))) :=
    step_at guardStep (.var 33) (by decide) (by decide)
  -- Specialize `hNH` with `v30 := push7T v32 v30`
  have hNHinst : Derives (.imp eventAtT
      (.imp (.lt (.var 33) (.succ (.var 1)))
        (.imp (row (.var 33) x) (.lt (.var 33) (.var 1))))) := by
    have a := imp_syl hNH (Derives.allElim 33 (.var 33) _ (safeSubst_var_self _ _))
    rw [form_subst_var_self] at a
    have s30 : SafeSubst 30 (push7T (.var 32) (.var 30))
        (.all 31
          (.imp (.lt (.var 33) (.succ (.var 1)))
            (.imp (row (.var 33) ⟨.num q, .var 30, push7 d (.var 31)⟩)
                  (.lt (.var 33) (.var 1))))) := by
      simp only [SafeSubst]
      exact Or.inr ⟨by simp [push7T, radix, Term.vars, vars_num_eq], trivial,
        safeSubst_row 30 (push7T (.var 32) (.var 30)) (.var 33) _
          (by simp [push7T, radix, Term.vars, vars_num_eq]), trivial⟩
    have b := imp_syl a (Derives.allElim 30 (push7T (.var 32) (.var 30)) _ s30)
    have sb : (Form.all 31
        (.imp (.lt (.var 33) (.succ (.var 1)))
          (.imp (row (.var 33) ⟨.num q, .var 30, push7 d (.var 31)⟩)
                (.lt (.var 33) (.var 1))))).subst 30 (push7T (.var 32) (.var 30)) =
        .all 31
        (.imp (.lt (.var 33) (.succ (.var 1)))
          (.imp (row (.var 33) x) (.lt (.var 33) (.var 1)))) := by
      simp only [Form.subst, if_neg (by decide : (31 : Nat) ≠ 30)]
      rw [subst_row 30 (push7T (.var 32) (.var 30)) (.var 33) _ (by decide)]
      simp [x, Term.subst, push7, push7T, radix, term_subst_num]
    rw [sb] at b
    have c := imp_syl b (Derives.allElim 31 (.var 31) _ (safeSubst_var_self _ _))
    rwa [form_subst_var_self] at c
  let ctx := Form.and (.and (.and guardTrace (.lt (.var 32) radix))
    (.lt (.var 33) (.succ (.var 1)))) (row (.var 33) x)
  have hLaw : Derives (.imp ctx (lawful guardStep (.var 1))) :=
    imp_syl (and_left _ _) (imp_syl (and_left _ _) (imp_syl (and_left _ _) (and_left _ _)))
  have hEv : Derives (.imp ctx eventAtT) :=
    imp_syl (and_left _ _) (imp_syl (and_left _ _) (imp_syl (and_left _ _) (and_right _ _)))
  have hDlt : Derives (.imp ctx (.lt (.var 32) radix)) :=
    imp_syl (and_left _ _) (imp_syl (and_left _ _) (and_right _ _))
  have hLe : Derives (.imp ctx (.lt (.var 33) (.succ (.var 1)))) :=
    imp_syl (and_left _ _) (and_right _ _)
  have hRow : Derives (.imp ctx (row (.var 33) x)) := and_right _ _
  have hLt : Derives (.imp ctx (.lt (.var 33) (.var 1))) :=
    imp_mp_ctx (imp_mp_ctx (imp_syl hEv hNHinst) hLe) hRow
  have hEdge : Derives (.imp ctx (edge guardStep (.var 33))) :=
    imp_mp_ctx (imp_syl hLaw hStepAt) hLt
  have hNext : Derives (.imp ctx (row (.succ (.var 33)) y)) :=
    imp_mp_ctx (imp_mp_ctx (imp_syl hDlt hTr) hRow) hEdge
  have body := discharge_and (discharge_and (discharge_and (and_ctx hLt hNext)))
  exact all_ctx 33 (guardTrace_fresh 33 (by decide))
    (all_ctx 30 (guardTrace_fresh 30 (by decide))
      (all_ctx 31 (guardTrace_fresh 31 (by decide))
        (all_ctx 32 (guardTrace_fresh 32 (by decide)) body)))

/-! ## 7. All 29 Non-Halting Arms of `SeededUnaryEntry.guard` -/

local macro "prove_right_arm" name:ident q:ident d:ident q':ident w:ident : command =>
  `(theorem $name : Derives (guardRightSpec $q $d $q' $w) :=
      lift_right_spec $q $d $q' $w
        (mk_right_arm $q $d $q' $w (by decide)
          ⟨by decide, by decide, by decide, by decide, by decide,
           by decide, by decide, by decide, by decide⟩)
        (mk_not_halt_state $q $d (by decide)))

local macro "prove_right_arm_q2" name:ident d:ident q':ident w:ident : command =>
  `(theorem $name : Derives (guardRightSpec qSHELF $d $q' $w) :=
      lift_right_spec qSHELF $d $q' $w
        (mk_right_arm qSHELF $d $q' $w (by decide)
          ⟨by decide, by decide, by decide, by decide, by decide,
           by decide, by decide, by decide, by decide⟩)
        (mk_not_halt_q2_digit $d (by decide) (by decide)))

local macro "prove_left_arm" name:ident q:ident d:ident q':ident w:ident : command =>
  `(theorem $name : Derives (guardLeftSpec $q $d $q' $w) :=
      lift_left_spec $q $d $q' $w
        (mk_left_arm $q $d $q' $w (by decide)
          ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
          ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
          ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
          ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
          ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
          ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
          ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩)
        (mk_not_halt_state $q $d (by decide)))

-- State 0 (FETCH, q=1): 1 right, 2 left
prove_right_arm arm_0_G qFETCH dG qSHELF dB
prove_left_arm  arm_0_X qFETCH dX qFX    dB
prove_left_arm  arm_0_P qFETCH dP qFU    dP

-- State 1 (SHELF, q=2): 2 right (and (1,G) is the sole explicit moving halt!)
prove_right_arm_q2 arm_1_X dX qSTRIP dE
prove_right_arm_q2 arm_1_P dP qSHELF dB

-- State 2 (STRIP/HIGH, q=3): 6 right
prove_right_arm arm_2_G qSTRIP dG qRESTORE dP
prove_right_arm arm_2_X qSTRIP dX qSTRIP   dO
prove_right_arm arm_2_E qSTRIP dE qSTRIP   dP
prove_right_arm arm_2_O qSTRIP dO qSTRIP   dX
prove_right_arm arm_2_P qSTRIP dP qRESTORE dP
prove_right_arm arm_2_B qSTRIP dB qSTRIP   dX

-- State 3 (FX, q=4): 4 right, 2 left
prove_right_arm arm_3_G qFX dG qRESTORE dP
prove_left_arm  arm_3_X qFX dX qFX      dO
prove_right_arm arm_3_E qFX dE qSTRIP   dE
prove_right_arm arm_3_O qFX dO qRESTORE dX
prove_left_arm  arm_3_P qFX dP qFX      dE
prove_right_arm arm_3_B qFX dB qRESTORE dX

-- State 4 (FU, q=5): 3 right, 3 left
prove_right_arm arm_4_G qFU dG qRESTORE dG
prove_left_arm  arm_4_X qFU dX qFU      dO
prove_right_arm arm_4_E qFU dE qRESTORE dP
prove_left_arm  arm_4_O qFU dO qFU      dO
prove_left_arm  arm_4_P qFU dP qFU      dE
prove_right_arm arm_4_B qFU dB qRESTORE dP

-- State 5 (RESTORE, q=6): 3 right, 3 left
prove_left_arm  arm_5_G qRESTORE dG qFETCH   dP
prove_right_arm arm_5_X qRESTORE dX qRESTORE dX
prove_right_arm arm_5_E qRESTORE dE qRESTORE dP
prove_right_arm arm_5_O qRESTORE dO qRESTORE dX
prove_left_arm  arm_5_P qRESTORE dP qFETCH   dP
prove_left_arm  arm_5_B qRESTORE dB qFETCH   dX

/-! ## 8. Term-Polymorphic Step Instantiators -/

/-- Instantiate any right-moving arm at arbitrary terms `t, l, r` avoiding only `{11}` and
    the substitution staging variables `{30, 31}`. -/
theorem instantiate_right_step {q d q' w : Nat}
    (hArm : Derives (guardRightSpec q d q' w))
    (t l r : Term)
    (ht11 : 11 ∉ t.vars) (hl11 : 11 ∉ l.vars) (hr11 : 11 ∉ r.vars)
    (ht30 : 30 ∉ t.vars) (ht31 : 31 ∉ t.vars) (hl31 : 31 ∉ l.vars) :
    Derives (.imp guardTrace
      (.imp (.lt t (.succ (.var 1)))
        (.imp (row t ⟨.num q, l, push7 d r⟩)
              (.and (.lt t (.var 1))
                    (row (.succ t) ⟨.num q', push7 w l, r⟩))))) := by
  have s33 : SafeSubst 33 t
      (.all 30 (.all 31
        (.imp (.lt (.var 33) (.succ (.var 1)))
          (.imp (row (.var 33) ⟨.num q, .var 30, push7 d (.var 31)⟩)
                (.and (.lt (.var 33) (.var 1))
                      (row (.succ (.var 33)) ⟨.num q', push7 w (.var 30), .var 31⟩)))))) := by
    simp only [SafeSubst, Form.and]
    exact Or.inr ⟨ht30, Or.inr ⟨ht31, trivial,
      safeSubst_row 33 t (.var 33) _ ht11, trivial,
      safeSubst_row 33 t (.succ (.var 33)) _ ht11⟩⟩
  have a := imp_syl hArm (Derives.allElim 33 t _ s33)
  simp only [Form.subst, Form.and, if_neg (by decide : (30 : Nat) ≠ 33),
    if_neg (by decide : (31 : Nat) ≠ 33)] at a
  rw [subst_row 33 t (.var 33) _ (by decide), subst_row 33 t (.succ (.var 33)) _ (by decide)] at a
  simp only [Term.subst, push7, radix, term_subst_num, ite_true,
    if_neg (by decide : (1 : Nat) ≠ 33), if_neg (by decide : (30 : Nat) ≠ 33),
    if_neg (by decide : (31 : Nat) ≠ 33)] at a
  have s30 : SafeSubst 30 l
      (.all 31
        (.imp (.lt t (.succ (.var 1)))
          (.imp (row t ⟨.num q, .var 30, push7 d (.var 31)⟩)
                (.and (.lt t (.var 1))
                      (row (.succ t) ⟨.num q', push7 w (.var 30), .var 31⟩))))) := by
    simp only [SafeSubst, Form.and]
    exact Or.inr ⟨hl31, trivial,
      safeSubst_row 30 l t _ hl11, trivial,
      safeSubst_row 30 l (.succ t) _ hl11⟩
  have b := imp_syl a (Derives.allElim 30 l _ s30)
  simp only [Form.subst, if_neg (by decide : (31 : Nat) ≠ 30)] at b
  rw [subst_row 30 l t _ (by decide), subst_row 30 l (.succ t) _ (by decide)] at b
  simp only [Term.subst, term_subst_num, ite_true,
    if_neg (by decide : (1 : Nat) ≠ 30), if_neg (by decide : (31 : Nat) ≠ 30),
    term_subst_of_not_mem _ _ _ ht30] at b
  have s31 : SafeSubst 31 r
      (.imp (.lt t (.succ (.var 1)))
        (.imp (row t ⟨.num q, l, push7 d (.var 31)⟩)
              (.and (.lt t (.var 1))
                    (row (.succ t) ⟨.num q', push7 w l, .var 31⟩)))) := by
    simp only [SafeSubst, Form.and]
    exact ⟨trivial, safeSubst_row 31 r t _ hr11, trivial, safeSubst_row 31 r (.succ t) _ hr11⟩
  have c := imp_syl b (Derives.allElim 31 r _ s31)
  simp only [Form.subst] at c
  rw [subst_row 31 r t _ (by decide), subst_row 31 r (.succ t) _ (by decide)] at c
  simp only [Term.subst, term_subst_num, ite_true,
    if_neg (by decide : (1 : Nat) ≠ 31),
    term_subst_of_not_mem _ _ _ ht31, term_subst_of_not_mem _ _ _ hl31] at c
  exact c

/-- Instantiate any left-moving arm at arbitrary terms `t, lTail, rTail, lDig` (`11 ∉ vars`). -/
theorem instantiate_left_step {q d q' w : Nat}
    (hArm : Derives (guardLeftSpec q d q' w))
    (t lTail rTail lDig : Term)
    (ht11 : 11 ∉ t.vars) (hl11 : 11 ∉ lTail.vars) (hr11 : 11 ∉ rTail.vars) (hd11 : 11 ∉ lDig.vars)
    (ht30 : 30 ∉ t.vars) (ht31 : 31 ∉ t.vars) (ht32 : 32 ∉ t.vars)
    (hl31 : 31 ∉ lTail.vars) (hl32 : 32 ∉ lTail.vars) (hr32 : 32 ∉ rTail.vars) :
    Derives (.imp guardTrace
      (.imp (.lt lDig radix)
        (.imp (.lt t (.succ (.var 1)))
          (.imp (row t ⟨.num q, push7T lDig lTail, push7 d rTail⟩)
                (.and (.lt t (.var 1))
                      (row (.succ t) ⟨.num q', lTail, push7T lDig (push7 w rTail)⟩)))))) := by
  have s33 : SafeSubst 33 t
      (.all 30 (.all 31 (.all 32
        (.imp (.lt (.var 32) radix)
          (.imp (.lt (.var 33) (.succ (.var 1)))
            (.imp (row (.var 33) ⟨.num q, push7T (.var 32) (.var 30), push7 d (.var 31)⟩)
                  (.and (.lt (.var 33) (.var 1))
                        (row (.succ (.var 33)) ⟨.num q', .var 30, push7T (.var 32) (push7 w (.var 31))⟩)))))))) := by
    simp only [SafeSubst, Form.and]
    exact Or.inr ⟨ht30, Or.inr ⟨ht31, Or.inr ⟨ht32, trivial, trivial,
      safeSubst_row 33 t (.var 33) _ ht11, trivial,
      safeSubst_row 33 t (.succ (.var 33)) _ ht11⟩⟩⟩
  have a := imp_syl hArm (Derives.allElim 33 t _ s33)
  simp only [Form.subst, Form.and,
    if_neg (by decide : (30 : Nat) ≠ 33), if_neg (by decide : (31 : Nat) ≠ 33),
    if_neg (by decide : (32 : Nat) ≠ 33)] at a
  rw [subst_row 33 t (.var 33) _ (by decide), subst_row 33 t (.succ (.var 33)) _ (by decide)] at a
  simp only [Term.subst, push7, push7T, radix, term_subst_num, ite_true,
    if_neg (by decide : (1 : Nat) ≠ 33), if_neg (by decide : (30 : Nat) ≠ 33),
    if_neg (by decide : (31 : Nat) ≠ 33), if_neg (by decide : (32 : Nat) ≠ 33)] at a
  have s30 : SafeSubst 30 lTail
      (.all 31 (.all 32
        (.imp (.lt (.var 32) radix)
          (.imp (.lt t (.succ (.var 1)))
            (.imp (row t ⟨.num q, push7T (.var 32) (.var 30), push7 d (.var 31)⟩)
                  (.and (.lt t (.var 1))
                        (row (.succ t) ⟨.num q', .var 30, push7T (.var 32) (push7 w (.var 31))⟩))))))) := by
    simp only [SafeSubst, Form.and]
    exact Or.inr ⟨hl31, Or.inr ⟨hl32, trivial, trivial,
      safeSubst_row 30 lTail t _ hl11, trivial,
      safeSubst_row 30 lTail (.succ t) _ hl11⟩⟩
  have b := imp_syl a (Derives.allElim 30 lTail _ s30)
  simp only [Form.subst,
    if_neg (by decide : (31 : Nat) ≠ 30), if_neg (by decide : (32 : Nat) ≠ 30)] at b
  rw [subst_row 30 lTail t _ (by decide), subst_row 30 lTail (.succ t) _ (by decide)] at b
  simp only [Term.subst, term_subst_num, ite_true,
    if_neg (by decide : (1 : Nat) ≠ 30), if_neg (by decide : (31 : Nat) ≠ 30),
    if_neg (by decide : (32 : Nat) ≠ 30), term_subst_of_not_mem _ _ _ ht30] at b
  have s31 : SafeSubst 31 rTail
      (.all 32
        (.imp (.lt (.var 32) radix)
          (.imp (.lt t (.succ (.var 1)))
            (.imp (row t ⟨.num q, push7T (.var 32) lTail, push7 d (.var 31)⟩)
                  (.and (.lt t (.var 1))
                        (row (.succ t) ⟨.num q', lTail, push7T (.var 32) (push7 w (.var 31))⟩)))))) := by
    simp only [SafeSubst, Form.and]
    exact Or.inr ⟨hr32, trivial, trivial,
      safeSubst_row 31 rTail t _ hr11, trivial,
      safeSubst_row 31 rTail (.succ t) _ hr11⟩
  have c := imp_syl b (Derives.allElim 31 rTail _ s31)
  simp only [Form.subst, if_neg (by decide : (32 : Nat) ≠ 31)] at c
  rw [subst_row 31 rTail t _ (by decide), subst_row 31 rTail (.succ t) _ (by decide)] at c
  simp only [Term.subst, term_subst_num, ite_true,
    if_neg (by decide : (1 : Nat) ≠ 31), if_neg (by decide : (32 : Nat) ≠ 31),
    term_subst_of_not_mem _ _ _ ht31, term_subst_of_not_mem _ _ _ hl31] at c
  have s32 : SafeSubst 32 lDig
      (.imp (.lt (.var 32) radix)
        (.imp (.lt t (.succ (.var 1)))
          (.imp (row t ⟨.num q, push7T (.var 32) lTail, push7 d rTail⟩)
                (.and (.lt t (.var 1))
                      (row (.succ t) ⟨.num q', lTail, push7T (.var 32) (push7 w rTail)⟩))))) := by
    simp only [SafeSubst, Form.and]
    exact ⟨trivial, trivial,
      safeSubst_row 32 lDig t _ hd11, trivial,
      safeSubst_row 32 lDig (.succ t) _ hd11⟩
  have d := imp_syl c (Derives.allElim 32 lDig _ s32)
  simp only [Form.subst] at d
  rw [subst_row 32 lDig t _ (by decide), subst_row 32 lDig (.succ t) _ (by decide)] at d
  simp only [Term.subst, term_subst_num, ite_true,
    if_neg (by decide : (1 : Nat) ≠ 32),
    term_subst_of_not_mem _ _ _ ht32, term_subst_of_not_mem _ _ _ hl32,
    term_subst_of_not_mem _ _ _ hr32] at d
  exact d

/-! ## 9. Clean Initial Row Extraction from `initAtZero` (No `var 14` Leakage) -/

def inputCell (i w : Term) : Form := (TMLibPA.Trace3Seed.slot 24 25 i w).toForm

def inputStepLocal (i : Term) : PosForm :=
  TMLibPA.Trace3Seed.withSlot 27 24 25 i
    (TMLibPA.Trace3Seed.withSlot 28 24 25 (.succ i)
      (.eq (.var 28) (push7 dX (.var 27))))

def inputEnd : PosForm :=
  TMLibPA.Trace3Seed.withSlot 27 24 25 (.var 0) (.eq (.var 14) (.mul radix (.var 27)))

def inputBody : PosForm :=
  .and (TMLibPA.Trace3Seed.withSlot 27 24 25 .zero (.eq (.var 27) .zero))
    (.and (.bAll 26 (.var 0) (inputStepLocal (.var 26))) inputEnd)

theorem inputCode_guard_eq :
    TMLibPA.UnaryTrace.inputCode 7 2 = .ex 24 (.ex 25 inputBody) := rfl

/-- Cleanly extracted initial state at `t = 0`:
    exists a β-coded unary X-run `v24, v25` starting at `0` with `c(i+1) = 2 + 7 * c(i)` for `i < v0`,
    whose value `v27` at `v0` satisfies `row 0 ⟨qFETCH, 0, 7 * v27⟩`.
    Free variables are strictly `{0, 2, 3, 4, 5, 6, 7}` (no trace scratch vars `12..18`). -/
def initExtracted : Form :=
  .ex 24 (.ex 25
    (.and (inputCell .zero .zero)
      (.and (.bAll 26 (.var 0) (inputStepLocal (.var 26)).toForm)
        (.ex 27 (.and (inputCell (.var 0) (.var 27))
                      (row .zero ⟨.num qFETCH, .zero, .mul radix (.var 27)⟩))))))

theorem initAtZero_extract : Derives (.imp initAtZero initExtracted) := by
  have hStep : Derives (.imp Form.top (.imp initAtZero initExtracted)) := by
    unfold initAtZero rowAtZero
    apply open_slot 12 2 3 .zero _ _ _ (by decide)
    apply open_slot 13 4 5 .zero _ _ _ (by decide)
    apply open_slot 14 6 7 .zero _ _ _ (by decide)
    let base := Form.and (.and (.and Form.top (readSlot 12 2 3 .zero))
      (readSlot 13 4 5 .zero)) (readSlot 14 6 7 .zero)
    let initForm := (TMLibPA.UnaryTrace.init guard 1).toForm
    let ctx := Form.and base initForm
    have hR12 : Derives (.imp ctx (readSlot 12 2 3 .zero)) :=
      imp_syl (and_left _ _) (imp_syl (and_left _ _) (imp_syl (and_left _ _) (and_right _ _)))
    have hR13 : Derives (.imp ctx (readSlot 13 4 5 .zero)) :=
      imp_syl (and_left _ _) (imp_syl (and_left _ _) (and_right _ _))
    have hR14 : Derives (.imp ctx (readSlot 14 6 7 .zero)) :=
      imp_syl (and_left _ _) (and_right _ _)
    have hQeq : Derives (.imp ctx (.eq qPre (.num qFETCH))) :=
      imp_syl (and_right _ _) (and_left _ _)
    have hLeq : Derives (.imp ctx (.eq lPre .zero)) :=
      imp_syl (and_right _ _) (imp_syl (and_right _ _) (and_left _ _))
    have hIn : Derives (.imp ctx (.ex 24 (.ex 25 inputBody.toForm))) :=
      imp_syl (and_right _ _) (imp_syl (and_right _ _) (and_right _ _))
    have repQ := restrict (readSlot 12 2 3 .zero) 12 (.num qFETCH) (by decide)
    have repL := restrict (readSlot 13 4 5 .zero) 13 .zero (by decide)
    have hQ0 : Derives (.imp ctx (TMLibPA.Trace3Seed.slot 2 3 .zero (.num qFETCH)).toForm) := by
      have eqQ : (readSlot 12 2 3 .zero).subst 12 (.num qFETCH) =
          (TMLibPA.Trace3Seed.slot 2 3 .zero (.num qFETCH)).toForm := by decide
      rw [eqQ] at repQ
      exact imp_mp_ctx (imp_syl hQeq repQ) hR12
    have hL0 : Derives (.imp ctx (TMLibPA.Trace3Seed.slot 4 5 .zero .zero).toForm) := by
      have eqL : (readSlot 13 4 5 .zero).subst 13 .zero =
          (TMLibPA.Trace3Seed.slot 4 5 .zero .zero).toForm := by decide
      rw [eqL] at repL
      exact imp_mp_ctx (imp_syl hLeq repL) hR13
    -- Extract `inputCell 0 0` from `withSlot 27 24 25 0 (v27 = 0)`
    have hZeroCell : Derives (.imp inputBody.toForm (inputCell .zero .zero)) := by
      have liftZero : Derives (.imp .top (.imp
          (TMLibPA.Trace3Seed.withSlot 27 24 25 .zero (.eq (.var 27) .zero)).toForm
          (inputCell .zero .zero))) := by
        apply open_slot 27 24 25 .zero _ _ _ (by decide)
        apply discharge_and
        have rep := restrict (inputCell .zero (.var 27)) 27 .zero (by decide)
        have eq0 : (inputCell .zero (.var 27)).subst 27 .zero = inputCell .zero .zero := by decide
        rw [eq0] at rep
        exact imp_mp_ctx (imp_syl (and_right _ _) rep) (imp_syl (and_left _ _) (and_right _ _))
      exact imp_syl (and_left _ _) (Derives.mp liftZero (Derives.eqRefl .zero))
    have hStepAll : Derives (.imp inputBody.toForm (.bAll 26 (.var 0) (inputStepLocal (.var 26)).toForm)) :=
      imp_syl (and_right _ _) (and_left _ _)
    have hEnd : Derives (.imp inputBody.toForm inputEnd.toForm) :=
      imp_syl (and_right _ _) (and_right _ _)
    let outer := Form.and (.and (TMLibPA.Trace3Seed.slot 2 3 .zero (.num qFETCH)).toForm
      (TMLibPA.Trace3Seed.slot 4 5 .zero .zero).toForm) (readSlot 14 6 7 .zero)
    let wantInner := Form.and (inputCell .zero .zero)
      (.and (.bAll 26 (.var 0) (inputStepLocal (.var 26)).toForm)
        (.ex 27 (.and (inputCell (.var 0) (.var 27))
                      (row .zero ⟨.num qFETCH, .zero, .mul radix (.var 27)⟩))))
    have openEnd : Derives (.imp (.and outer inputBody.toForm)
        (.ex 27 (.and (inputCell (.var 0) (.var 27))
                      (row .zero ⟨.num qFETCH, .zero, .mul radix (.var 27)⟩)))) := by
      have stepEnd : Derives (.imp outer (.imp inputEnd.toForm
          (.ex 27 (.and (inputCell (.var 0) (.var 27))
                        (row .zero ⟨.num qFETCH, .zero, .mul radix (.var 27)⟩))))) := by
        unfold inputEnd
        apply open_slot 27 24 25 (.var 0) _ _ _ (by decide)
        let g := Form.and (.and outer (readSlot 27 24 25 (.var 0))) (.eq rPre (.mul radix (.var 27)))
        have hOut : Derives (.imp g outer) := imp_syl (and_left _ _) (and_left _ _)
        have hCell : Derives (.imp g (inputCell (.var 0) (.var 27))) :=
          imp_syl (and_left _ _) (and_right _ _)
        have hR14' : Derives (.imp g (readSlot 14 6 7 .zero)) := imp_syl hOut (and_right _ _)
        have repR := restrict (readSlot 14 6 7 .zero) 14 (.mul radix (.var 27)) (by decide)
        have eqR : (readSlot 14 6 7 .zero).subst 14 (.mul radix (.var 27)) =
            (TMLibPA.Trace3Seed.slot 6 7 .zero (.mul radix (.var 27))).toForm := by decide
        rw [eqR] at repR
        have hR0 : Derives (.imp g (TMLibPA.Trace3Seed.slot 6 7 .zero (.mul radix (.var 27))).toForm) :=
          imp_mp_ctx (imp_syl (and_right _ _) repR) hR14'
        have hRow0 : Derives (.imp g (row .zero ⟨.num qFETCH, .zero, .mul radix (.var 27)⟩)) :=
          and_ctx (imp_syl hOut (imp_syl (and_left _ _) (and_left _ _)))
            (and_ctx (imp_syl hOut (imp_syl (and_left _ _) (and_right _ _))) hR0)
        have hPack := ex_enter 27 (.var 27)
          (.and (inputCell (.var 0) (.var 27))
                (row .zero ⟨.num qFETCH, .zero, .mul radix (.var 27)⟩))
          (safeSubst_var_self _ _)
        rw [form_subst_var_self] at hPack
        exact discharge_and (imp_syl (and_ctx hCell hRow0) hPack)
      exact imp_mp_ctx (imp_syl (and_left _ _) stepEnd) (imp_syl (and_right _ _) hEnd)
    have hPack2425 : Derives (.imp (.and outer inputBody.toForm) initExtracted) := by
      have inner : Derives (.imp (.and outer inputBody.toForm) wantInner) :=
        and_ctx (imp_syl (and_right _ _) hZeroCell)
          (and_ctx (imp_syl (and_right _ _) hStepAll) openEnd)
      have e25 := ex_enter 25 (.var 25) wantInner (safeSubst_var_self _ _)
      rw [form_subst_var_self] at e25
      have e24 := ex_enter 24 (.var 24) (.ex 25 wantInner) (safeSubst_var_self _ _)
      rw [form_subst_var_self] at e24
      exact imp_syl inner (imp_syl e25 e24)
    have hClose : Derives (.imp (.ex 24 (.ex 25 inputBody.toForm)) (.imp outer initExtracted)) :=
      ex_close 24 (by decide) (ex_close 25 (by decide) (imp_swap (discharge_and hPack2425)))
    exact discharge_and (imp_mp_ctx (imp_syl hIn hClose) (and_ctx (and_ctx hQ0 hL0) hR14))
  exact Derives.mp hStep (Derives.eqRefl .zero)

#print axioms arm_0_G
#print axioms arm_0_X
#print axioms arm_1_X
#print axioms arm_5_B
#print axioms instantiate_right_step
#print axioms instantiate_left_step
#print axioms initAtZero_extract

end Stair28ToHardy.Radix7Tape
