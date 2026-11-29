import Init
import BeeperPA.EngineMain

/-!
# First-Class Marked-Transition Specification, Uniform PA Encoding, Controls, & Padded-Worm Engine

Provides a direct, zero-state-overhead formalization of single-marked-transition
beeping Turing machines `(M : Spec.Machine) (qMark : Nat) (symMark : Bool)` over
`import Init` + `BeeperPA.EngineMain` only (no `Std`):

1. **Semantic Definitions**:
   `MarkedBeepAt`, `MarkedBeepsInfinitelyOften`, `markedBeepCount`,
   `MarkedBeepsInfinitelyManyTimes`, and `markedBeepsInfinitelyOften_iff_manyTimes`.
2. **Uniform Negation-Free First-Order PA Trace Formulas**:
   `readZeroForm`, `readOneForm`, `readSymForm`, `markedCountStepForm`,
   `markedBeepAtForm`, `markedBeepAtNumeralForm`, `markedBeepsInfinitelyOftenForm`,
   `markedSeenByForm`, `markedBeepsInfinitelyManyTimesForm`, plus the
   negated-`EventuallySilent` variants `markedNotEventuallySilentForm` and
   `notEventuallySilentForm` with classical `Spec.PA.Derives` equivalences.
3. **Exact Semantic Faithfulness & Positive Controls**:
   `markedBeepAtForm_exact`, `markedBeepAtNumeralForm_exact`,
   `markedBeepsInfinitelyOftenForm_exact`, `markedNotEventuallySilentForm_exact`,
   `markedSeenByForm_exact`, `markedBeepsInfinitelyManyTimesForm_exact`,
   `pa_derives_finite_marked_beep`, and `pa_derives_trivial_marked_beeper`.
4. **General Marked Padded-Worm Engine (`Worm.SimulatesMarkedPaddedWorm`)**:
   `marked_padded_worm_beeps_infinitely_often`,
   `marked_padded_worm_beeps_infinitely_many_times`,
   `marked_padded_worm_pa_independent_infinitely_often`,
   `marked_padded_worm_pa_independent_notEventuallySilent`, and
   `marked_padded_worm_pa_independent_infinitely_many_times`.
-/

set_option autoImplicit false

namespace BeeperPA

/-! ## 1. Semantic Definitions & Counter Equivalence -/

/-- Transition `t` (starting from configuration `Spec.run M t`) fires the marked arm
    `(qMark, symMark)`, matching `Shared.Beeping.Machines.Machine.singleMarked`. -/
def MarkedBeepAt (M : Spec.Machine) (qMark : Nat) (symMark : Bool) (t : Nat) : Prop :=
  (Spec.run M t).state = some qMark ∧ (Spec.run M t).tape (Spec.run M t).head = symMark

/-- `M` fires the marked transition `(qMark, symMark)` at arbitrarily large steps. -/
def MarkedBeepsInfinitelyOften (M : Spec.Machine) (qMark : Nat) (symMark : Bool) : Prop :=
  ∀ N : Nat, ∃ t : Nat, N ≤ t ∧ MarkedBeepAt M qMark symMark t

/-- Number of steps in `0 .. t-1` at which `M` fires the marked transition `(qMark, symMark)`. -/
def markedBeepCount (M : Spec.Machine) (qMark : Nat) (symMark : Bool) : Nat → Nat
  | 0 => 0
  | t + 1 =>
    markedBeepCount M qMark symMark t +
      if ((Spec.run M t).state == some qMark) && ((Spec.run M t).tape (Spec.run M t).head == symMark)
      then 1 else 0

/-- `M` accumulates arbitrarily many firings of the marked transition `(qMark, symMark)`. -/
def MarkedBeepsInfinitelyManyTimes (M : Spec.Machine) (qMark : Nat) (symMark : Bool) : Prop :=
  ∀ n : Nat, ∃ t : Nat, n < markedBeepCount M qMark symMark t

namespace MarkedPATrace
open Spec Spec.PA Spec.TraceEncoding PATrace

theorem markedBeepBool_eq_true_iff (M : Machine) (qMark : Nat) (symMark : Bool) (t : Nat) :
    (((run M t).state == some qMark) && ((run M t).tape (run M t).head == symMark)) = true ↔
      MarkedBeepAt M qMark symMark t := by
  simp only [Bool.and_eq_true, beq_iff_eq]
  rfl

theorem markedBeepCount_succ_of_beep {M : Machine} {qMark : Nat} {symMark : Bool} {t : Nat}
    (h : MarkedBeepAt M qMark symMark t) :
    markedBeepCount M qMark symMark (t + 1) = markedBeepCount M qMark symMark t + 1 := by
  have hb : (((run M t).state == some qMark) && ((run M t).tape (run M t).head == symMark)) = true :=
    (markedBeepBool_eq_true_iff M qMark symMark t).mpr h
  simp only [markedBeepCount, hb, ite_true]

theorem markedBeepCount_succ_of_not_beep {M : Machine} {qMark : Nat} {symMark : Bool} {t : Nat}
    (h : ¬ MarkedBeepAt M qMark symMark t) :
    markedBeepCount M qMark symMark (t + 1) = markedBeepCount M qMark symMark t := by
  have hb : (((run M t).state == some qMark) && ((run M t).tape (run M t).head == symMark)) = false :=
    Bool.eq_false_iff.mpr fun ht => h ((markedBeepBool_eq_true_iff M qMark symMark t).mp ht)
  simp [markedBeepCount, hb]

theorem markedBeepCount_step_le (M : Machine) (qMark : Nat) (symMark : Bool) (t : Nat) :
    markedBeepCount M qMark symMark (t + 1) ≤ markedBeepCount M qMark symMark t + 1 := by
  dsimp only [markedBeepCount]
  split <;> omega

theorem markedBeepCount_le_time (M : Machine) (qMark : Nat) (symMark : Bool) :
    (t : Nat) → markedBeepCount M qMark symMark t ≤ t
  | 0 => Nat.le_refl 0
  | t + 1 => by
    have ih := markedBeepCount_le_time M qMark symMark t
    have hs := markedBeepCount_step_le M qMark symMark t
    omega

theorem markedBeepCount_mono (M : Machine) (qMark : Nat) (symMark : Bool) {t₁ t₂ : Nat}
    (h : t₁ ≤ t₂) :
    markedBeepCount M qMark symMark t₁ ≤ markedBeepCount M qMark symMark t₂ := by
  induction t₂ with
  | zero =>
    have h0 : t₁ = 0 := by omega
    subst h0
    exact Nat.le_refl _
  | succ t₂ ih =>
    by_cases heq : t₁ = t₂ + 1
    · subst heq; exact Nat.le_refl _
    · have hle : t₁ ≤ t₂ := by omega
      simp only [markedBeepCount]
      exact Nat.le_trans (ih hle) (Nat.le_add_right _ _)

theorem markedBeepCount_inc_of_beepAt (M : Machine) (qMark : Nat) (symMark : Bool)
    {a b t : Nat} (ha : a ≤ t) (hb : t < b) (hbeep : MarkedBeepAt M qMark symMark t) :
    markedBeepCount M qMark symMark a + 1 ≤ markedBeepCount M qMark symMark b := by
  have h1 : markedBeepCount M qMark symMark a ≤ markedBeepCount M qMark symMark t :=
    markedBeepCount_mono M qMark symMark ha
  have h2 : markedBeepCount M qMark symMark (t + 1) = markedBeepCount M qMark symMark t + 1 :=
    markedBeepCount_succ_of_beep hbeep
  have h3 : markedBeepCount M qMark symMark (t + 1) ≤ markedBeepCount M qMark symMark b :=
    markedBeepCount_mono M qMark symMark (by omega : t + 1 ≤ b)
  omega

theorem markedBeepCount_eq_of_quiet (M : Machine) (qMark : Nat) (symMark : Bool)
    {a b : Nat} (hab : a ≤ b)
    (hquiet : ∀ t : Nat, a ≤ t → t < b → ¬ MarkedBeepAt M qMark symMark t) :
    markedBeepCount M qMark symMark b = markedBeepCount M qMark symMark a := by
  induction hab with
  | refl => rfl
  | @step m ham ih =>
    have ihm := ih (fun t h1 h2 => hquiet t h1 (Nat.lt_succ_of_lt h2))
    have hno : ¬ MarkedBeepAt M qMark symMark m := hquiet m ham (Nat.lt_succ_self m)
    rw [markedBeepCount_succ_of_not_beep hno, ihm]

theorem markedBeepCount_lt_imp_exists_beep {M : Machine} {qMark : Nat} {symMark : Bool} {N T : Nat}
    (h : markedBeepCount M qMark symMark N < markedBeepCount M qMark symMark T) :
    ∃ t : Nat, N ≤ t ∧ t < T ∧ MarkedBeepAt M qMark symMark t := by
  induction T with
  | zero =>
    simp [markedBeepCount] at h
  | succ t ih =>
    by_cases hb : MarkedBeepAt M qMark symMark t
    · by_cases hN : N ≤ t
      · exact ⟨t, hN, Nat.lt_succ_self t, hb⟩
      · have hle : t + 1 ≤ N := by omega
        have hm := markedBeepCount_mono M qMark symMark hle
        omega
    · rw [markedBeepCount_succ_of_not_beep hb] at h
      obtain ⟨t', hN, ht', hb'⟩ := ih h
      exact ⟨t', hN, by omega, hb'⟩

end MarkedPATrace

theorem markedBeepsInfinitelyOften_iff_manyTimes
    (M : Spec.Machine) (qMark : Nat) (symMark : Bool) :
    MarkedBeepsInfinitelyOften M qMark symMark ↔
      MarkedBeepsInfinitelyManyTimes M qMark symMark := by
  constructor
  · intro h n
    induction n with
    | zero =>
      obtain ⟨t, _, hb⟩ := h 0
      refine ⟨t + 1, ?_⟩
      rw [MarkedPATrace.markedBeepCount_succ_of_beep hb]
      omega
    | succ n ih =>
      obtain ⟨t₀, ht₀⟩ := ih
      obtain ⟨t, ht_ge, hb⟩ := h t₀
      refine ⟨t + 1, ?_⟩
      have hm := MarkedPATrace.markedBeepCount_mono M qMark symMark ht_ge
      rw [MarkedPATrace.markedBeepCount_succ_of_beep hb]
      omega
  · intro h N
    obtain ⟨T, hT⟩ := h (markedBeepCount M qMark symMark N)
    obtain ⟨t, hN, _, hb⟩ := MarkedPATrace.markedBeepCount_lt_imp_exists_beep hT
    exact ⟨t, hN, hb⟩

/-! ## 2. Uniform First-Order PA Trace Formulas for Marked Transitions -/

/-- Positive Σ₀ parity check `rTerm % 2 = 0` (`r.testBit 0 = false`, scanned symbol is `false`),
    using fresh quotient binder `var 24`. Note that in `Spec.TraceEncoding`, `.var 14` (`r`,
    decoded from `br/cr`) stores `(tape (head + j))_{j ≥ 0}`, so bit `0` of `.var 14` is `tape head`. -/
def readZeroForm (rTerm : Spec.PA.Term) : Spec.PA.Form :=
  .bEx 24 (.succ rTerm) (.eq rTerm (.mul (.num 2) (.var 24)))

/-- Positive Σ₀ parity check `rTerm % 2 = 1` (`r.testBit 0 = true`, scanned symbol is `true`),
    using fresh quotient binder `var 24`. -/
def readOneForm (rTerm : Spec.PA.Term) : Spec.PA.Form :=
  .bEx 24 (.succ rTerm) (.eq rTerm (.add (.mul (.num 2) (.var 24)) (.num 1)))

/-- Positive Σ₀ check that bit `0` of `rTerm` equals `symMark`. -/
def readSymForm (symMark : Bool) (rTerm : Spec.PA.Term) : Spec.PA.Form :=
  if symMark then readOneForm rTerm else readZeroForm rTerm

/-- 3-column β-coded trace for `MarkedBeepAt M qMark symMark tTerm` (`tTerm` uses vars `< 2`).
    Runs `steps3` up to `tTerm` and checks at `tTerm` that state `.var 12 = qMark + 1` and
    right-half-tape head bit `.var 14` matches `symMark`. -/
def markedBeepAtForm (M : Spec.Machine) (qMark : Nat) (symMark : Bool)
    (tTerm : Spec.PA.Term) : Spec.PA.Form :=
  let bs := Spec.PA.Term.var 2; let cs := Spec.PA.Term.var 3
  let bl := Spec.PA.Term.var 4; let cl := Spec.PA.Term.var 5
  let br := Spec.PA.Term.var 6; let cr := Spec.PA.Term.var 7
  let rowBnd := Spec.PA.Term.add (.num (M.table.length + 2))
    (.add (.num 1) (.mul (.succ tTerm) (.add (.num 1) (.add cs (.add cl cr)))))
  let init3 := Spec.TraceEncoding.conjList
    [ Spec.TraceEncoding.betaForm bs cs .zero (.num (M.entry + 1))
    , Spec.TraceEncoding.betaForm bl cl .zero .zero
    , Spec.TraceEncoding.betaForm br cr .zero .zero ]
  let decode3 (idx : Spec.PA.Term) (base : Nat) : Spec.PA.Form :=
    Spec.TraceEncoding.conjList
      [ Spec.TraceEncoding.betaForm bs cs idx (.var base)
      , Spec.TraceEncoding.betaForm bl cl idx (.var (base + 1))
      , Spec.TraceEncoding.betaForm br cr idx (.var (base + 2)) ]
  let steps3 :=
    Spec.PA.Form.bAll 10 tTerm <|
      .bEx 12 rowBnd <| .bEx 13 rowBnd <| .bEx 14 rowBnd <|
      .bEx 16 rowBnd <| .bEx 17 rowBnd <| .bEx 18 rowBnd <|
        Spec.TraceEncoding.conjList
          [decode3 (.var 10) 12, decode3 (.succ (.var 10)) 16, Spec.TraceEncoding.stepForm3 M]
  let final3 :=
    Spec.PA.Form.bEx 12 rowBnd <| .bEx 13 rowBnd <| .bEx 14 rowBnd <|
      Spec.TraceEncoding.conjList
        [ decode3 tTerm 12
        , .eq (.var 12) (.num (qMark + 1))
        , readSymForm symMark (.var 14) ]
  .ex 2 <| .ex 3 <| .ex 4 <| .ex 5 <| .ex 6 <| .ex 7 <|
    Spec.TraceEncoding.conjList [init3, steps3, final3]

/-- Closed Σ₁ instance `markedBeepAtForm M qMark symMark (num t)`. -/
def markedBeepAtNumeralForm (M : Spec.Machine) (qMark : Nat) (symMark : Bool) (t : Nat) :
    Spec.PA.Form :=
  markedBeepAtForm M qMark symMark (.num t)

/-- Uniform PA sentence for "`M` fires `(qMark, symMark)` infinitely often":
    `∀ N, ∃ t, N ≤ t ∧ markedBeepAtForm M qMark symMark t`. -/
def markedBeepsInfinitelyOftenForm (M : Spec.Machine) (qMark : Nat) (symMark : Bool) :
    Spec.PA.Form :=
  .all 0 (.ex 1 (.and (.le (.var 0) (.var 1)) (markedBeepAtForm M qMark symMark (.var 1))))

/-- Negated-`EventuallySilent` PA sentence for `(M, qMark, symMark)`:
    `¬ ∃ T, ∀ t, T ≤ t → ¬ markedBeepAtForm M qMark symMark t`. -/
def markedNotEventuallySilentForm (M : Spec.Machine) (qMark : Nat) (symMark : Bool) :
    Spec.PA.Form :=
  .neg (.ex 0 (.all 1 (.imp (.le (.var 0) (.var 1))
    (.neg (markedBeepAtForm M qMark symMark (.var 1))))))

/-- Negated-`EventuallySilent` PA sentence for state-visit beeping `(M, qBeep)`:
    `¬ ∃ T, ∀ t, T ≤ t → ¬ beepAtForm M qBeep t`. -/
def notEventuallySilentForm (M : Spec.Machine) (qBeep : Nat) : Spec.PA.Form :=
  .neg (.ex 0 (.all 1 (.imp (.le (.var 0) (.var 1))
    (.neg (Spec.beepAtForm M qBeep (.var 1))))))

/-- Negation-free positive counter-step relation for 4-column marked trace:
    increments `k` (`var 15` -> `var 19`) iff `.var 12 = qMark + 1` and head bit of `.var 14`
    equals `symMark`; preserves `k` when `.var 12 < qMark + 1`, `qMark + 1 < .var 12`, or
    head bit of `.var 14` equals `!symMark`. -/
def markedCountStepForm (qMark : Nat) (symMark : Bool) : Spec.PA.Form :=
  let s := Spec.PA.Term.var 12
  let r := Spec.PA.Term.var 14
  let k := Spec.PA.Term.var 15
  let k' := Spec.PA.Term.var 19
  let qTerm := Spec.PA.Term.num (qMark + 1)
  Spec.TraceEncoding.disjList
    [ .and (.and (.eq s qTerm) (readSymForm symMark r)) (.eq k' (.succ k))
    , .and (.lt s qTerm) (.eq k' k)
    , .and (.lt qTerm s) (.eq k' k)
    , .and (readSymForm (!symMark) r) (.eq k' k) ]

/-- 4-column β-coded trace for `nTerm < markedBeepCount M qMark symMark tTerm` (`vars < 2`). -/
def markedSeenByForm (M : Spec.Machine) (qMark : Nat) (symMark : Bool)
    (nTerm tTerm : Spec.PA.Term) : Spec.PA.Form :=
  let bs := Spec.PA.Term.var 2; let cs := Spec.PA.Term.var 3
  let bl := Spec.PA.Term.var 4; let cl := Spec.PA.Term.var 5
  let br := Spec.PA.Term.var 6; let cr := Spec.PA.Term.var 7
  let bk := Spec.PA.Term.var 8; let ck := Spec.PA.Term.var 9
  let rowBnd := Spec.PA.Term.add (.num (M.table.length + 2))
    (.add (.num 1) (.mul (.succ tTerm) (.add (.num 1) (.add cs (.add cl (.add cr ck))))))
  let init4 := Spec.TraceEncoding.conjList
    [ Spec.TraceEncoding.betaForm bs cs .zero (.num (M.entry + 1))
    , Spec.TraceEncoding.betaForm bl cl .zero .zero
    , Spec.TraceEncoding.betaForm br cr .zero .zero
    , Spec.TraceEncoding.betaForm bk ck .zero .zero ]
  let decode4 (idx : Spec.PA.Term) (base : Nat) : Spec.PA.Form :=
    Spec.TraceEncoding.conjList
      [ Spec.TraceEncoding.betaForm bs cs idx (.var base)
      , Spec.TraceEncoding.betaForm bl cl idx (.var (base + 1))
      , Spec.TraceEncoding.betaForm br cr idx (.var (base + 2))
      , Spec.TraceEncoding.betaForm bk ck idx (.var (base + 3)) ]
  let steps4 :=
    Spec.PA.Form.bAll 10 tTerm <|
      .bEx 12 rowBnd <| .bEx 13 rowBnd <| .bEx 14 rowBnd <| .bEx 15 rowBnd <|
      .bEx 16 rowBnd <| .bEx 17 rowBnd <| .bEx 18 rowBnd <| .bEx 19 rowBnd <|
        Spec.TraceEncoding.conjList
          [ decode4 (.var 10) 12
          , decode4 (.succ (.var 10)) 16
          , Spec.TraceEncoding.stepForm3 M
          , markedCountStepForm qMark symMark ]
  let final4 :=
    Spec.PA.Form.bEx 12 rowBnd <| .bEx 13 rowBnd <| .bEx 14 rowBnd <| .bEx 15 rowBnd <|
      .and (decode4 tTerm 12) (.lt nTerm (.var 15))
  .ex 2 <| .ex 3 <| .ex 4 <| .ex 5 <| .ex 6 <| .ex 7 <| .ex 8 <| .ex 9 <|
    Spec.TraceEncoding.conjList [init4, steps4, final4]

/-- Uniform PA sentence for "`M` fires `(qMark, symMark)` infinitely many times":
    `∀ n, ∃ t, n < markedBeepCount M qMark symMark t`. -/
def markedBeepsInfinitelyManyTimesForm (M : Spec.Machine) (qMark : Nat) (symMark : Bool) :
    Spec.PA.Form :=
  .all 0 (.ex 1 (markedSeenByForm M qMark symMark (.var 0) (.var 1)))

/-! ### Classical PA Equivalence Between `¬ EventuallySilent` and `InfinitelyOften` -/

namespace MarkedPALogic
open Spec.PA PAControls

/-- General Hilbert implication `¬ ∃ x, ∀ y, (L → ¬ B) ⊢ ∀ x, ∃ y, (L ∧ B)`. -/
theorem notExAllImpNeg_imp_allExAnd (x y : Nat) (L B : Form) :
    Derives (.imp (.neg (.ex x (.all y (.imp L (.neg B)))))
                  (.all x (.ex y (.and L B)))) := by
  let P : Form := .imp L (.neg B)
  have h1 : Derives (.imp (.neg (.neg P)) P) := dne P
  have h2 : Derives (.imp (.all y (.neg (.neg P))) (.all y P)) :=
    Derives.mp (Derives.allDist y (.neg (.neg P)) P) (Derives.gen y h1)
  have h3 : Derives (.imp (.neg (.all y P)) (.ex y (.and L B))) :=
    contrapos h2
  have h4 : Derives (.imp (.all x (.neg (.all y P))) (.all x (.ex y (.and L B)))) :=
    Derives.mp (Derives.allDist x (.neg (.all y P)) (.ex y (.and L B))) (Derives.gen x h3)
  exact imp_syl (dne (.all x (.neg (.all y P)))) h4

/-- Converse Hilbert implication `∀ x, ∃ y, (L ∧ B) ⊢ ¬ ∃ x, ∀ y, (L → ¬ B)`. -/
theorem allExAnd_imp_notExAllImpNeg (x y : Nat) (L B : Form) :
    Derives (.imp (.all x (.ex y (.and L B)))
                  (.neg (.ex x (.all y (.imp L (.neg B)))))) := by
  let P : Form := .imp L (.neg B)
  have h1 : Derives (.imp P (.neg (.neg P))) := dni P
  have h2 : Derives (.imp (.all y P) (.all y (.neg (.neg P)))) :=
    Derives.mp (Derives.allDist y P (.neg (.neg P))) (Derives.gen y h1)
  have h3 : Derives (.imp (.ex y (.and L B)) (.neg (.all y P))) :=
    contrapos h2
  have h4 : Derives (.imp (.all x (.ex y (.and L B))) (.all x (.neg (.all y P)))) :=
    Derives.mp (Derives.allDist x (.ex y (.and L B)) (.neg (.all y P))) (Derives.gen x h3)
  exact imp_syl h4 (dni (.all x (.neg (.all y P))))

end MarkedPALogic

theorem markedNotEventuallySilent_imp_infinitelyOften
    (M : Spec.Machine) (qMark : Nat) (symMark : Bool) :
    Spec.PA.Derives (.imp (markedNotEventuallySilentForm M qMark symMark)
                          (markedBeepsInfinitelyOftenForm M qMark symMark)) :=
  MarkedPALogic.notExAllImpNeg_imp_allExAnd 0 1 (.le (.var 0) (.var 1))
    (markedBeepAtForm M qMark symMark (.var 1))

theorem markedInfinitelyOften_imp_notEventuallySilent
    (M : Spec.Machine) (qMark : Nat) (symMark : Bool) :
    Spec.PA.Derives (.imp (markedBeepsInfinitelyOftenForm M qMark symMark)
                          (markedNotEventuallySilentForm M qMark symMark)) :=
  MarkedPALogic.allExAnd_imp_notExAllImpNeg 0 1 (.le (.var 0) (.var 1))
    (markedBeepAtForm M qMark symMark (.var 1))

theorem pa_derives_marked_infinitely_often_of_notEventuallySilent
    {M : Spec.Machine} {qMark : Nat} {symMark : Bool}
    (h : Spec.PA.Derives (markedNotEventuallySilentForm M qMark symMark)) :
    Spec.PA.Derives (markedBeepsInfinitelyOftenForm M qMark symMark) :=
  Spec.PA.Derives.mp (markedNotEventuallySilent_imp_infinitelyOften M qMark symMark) h

theorem pa_derives_markedNotEventuallySilent_iff
    (M : Spec.Machine) (qMark : Nat) (symMark : Bool) :
    Spec.PA.Derives (markedNotEventuallySilentForm M qMark symMark) ↔
      Spec.PA.Derives (markedBeepsInfinitelyOftenForm M qMark symMark) :=
  ⟨pa_derives_marked_infinitely_often_of_notEventuallySilent,
   Spec.PA.Derives.mp (markedInfinitelyOften_imp_notEventuallySilent M qMark symMark)⟩

theorem notEventuallySilent_imp_infinitelyOften (M : Spec.Machine) (qBeep : Nat) :
    Spec.PA.Derives (.imp (notEventuallySilentForm M qBeep)
                          (Spec.beepsInfinitelyOftenForm M qBeep)) :=
  MarkedPALogic.notExAllImpNeg_imp_allExAnd 0 1 (.le (.var 0) (.var 1))
    (Spec.beepAtForm M qBeep (.var 1))

theorem infinitelyOften_imp_notEventuallySilent (M : Spec.Machine) (qBeep : Nat) :
    Spec.PA.Derives (.imp (Spec.beepsInfinitelyOftenForm M qBeep)
                          (notEventuallySilentForm M qBeep)) :=
  MarkedPALogic.allExAnd_imp_notExAllImpNeg 0 1 (.le (.var 0) (.var 1))
    (Spec.beepAtForm M qBeep (.var 1))

theorem pa_derives_infinitely_often_of_notEventuallySilent
    {M : Spec.Machine} {qBeep : Nat}
    (h : Spec.PA.Derives (notEventuallySilentForm M qBeep)) :
    Spec.PA.Derives (Spec.beepsInfinitelyOftenForm M qBeep) :=
  Spec.PA.Derives.mp (notEventuallySilent_imp_infinitelyOften M qBeep) h

theorem pa_derives_notEventuallySilent_iff (M : Spec.Machine) (qBeep : Nat) :
    Spec.PA.Derives (notEventuallySilentForm M qBeep) ↔
      Spec.PA.Derives (Spec.beepsInfinitelyOftenForm M qBeep) :=
  ⟨pa_derives_infinitely_often_of_notEventuallySilent,
   Spec.PA.Derives.mp (infinitelyOften_imp_notEventuallySilent M qBeep)⟩

/-! ## 3. Exact Semantic Faithfulness of Marked PA Trace Formulas -/

namespace MarkedPATrace
open Spec Spec.PA Spec.TraceEncoding PATrace

theorem readZeroForm_holds (rTerm : Term) (env : Env) (ht24 : 24 ∉ rTerm.vars) :
    (readZeroForm rTerm).holds env ↔ (rTerm.eval env).testBit 0 = false := by
  unfold readZeroForm
  rw [bEx_holds env 24 (.succ rTerm) _ ht24]
  constructor
  · rintro ⟨half, _, heq⟩
    change rTerm.eval (env.update 24 half) =
      (Term.mul (.num 2) (.var 24)).eval (env.update 24 half) at heq
    rw [eval_update_of_not_mem env rTerm 24 half ht24] at heq
    simp only [Term.eval, eval_num, Env.update, ite_true] at heq
    rw [Nat.testBit_zero]
    have hm : rTerm.eval env % 2 = 0 := by omega
    simp [hm]
  · intro htb
    rw [Nat.testBit_zero] at htb
    have hne1 : rTerm.eval env % 2 ≠ 1 := of_decide_eq_false htb
    refine ⟨rTerm.eval env / 2, by simp [Term.eval]; omega, ?_⟩
    change rTerm.eval (env.update 24 (rTerm.eval env / 2)) =
      (Term.mul (.num 2) (.var 24)).eval (env.update 24 (rTerm.eval env / 2))
    rw [eval_update_of_not_mem env rTerm 24 _ ht24]
    simp only [Term.eval, eval_num, Env.update, ite_true]
    omega

theorem readOneForm_holds (rTerm : Term) (env : Env) (ht24 : 24 ∉ rTerm.vars) :
    (readOneForm rTerm).holds env ↔ (rTerm.eval env).testBit 0 = true := by
  unfold readOneForm
  rw [bEx_holds env 24 (.succ rTerm) _ ht24]
  constructor
  · rintro ⟨half, _, heq⟩
    change rTerm.eval (env.update 24 half) =
      (Term.add (.mul (.num 2) (.var 24)) (.num 1)).eval (env.update 24 half) at heq
    rw [eval_update_of_not_mem env rTerm 24 half ht24] at heq
    simp only [Term.eval, eval_num, Env.update, ite_true] at heq
    rw [Nat.testBit_zero]
    have hm : rTerm.eval env % 2 = 1 := by omega
    simp [hm]
  · intro htb
    rw [Nat.testBit_zero] at htb
    have hm1 : rTerm.eval env % 2 = 1 := of_decide_eq_true htb
    refine ⟨rTerm.eval env / 2, by simp [Term.eval]; omega, ?_⟩
    change rTerm.eval (env.update 24 (rTerm.eval env / 2)) =
      (Term.add (.mul (.num 2) (.var 24)) (.num 1)).eval (env.update 24 (rTerm.eval env / 2))
    rw [eval_update_of_not_mem env rTerm 24 _ ht24]
    simp only [Term.eval, eval_num, Env.update, ite_true]
    omega

theorem readSymForm_holds (symMark : Bool) (rTerm : Term) (env : Env) (ht24 : 24 ∉ rTerm.vars) :
    (readSymForm symMark rTerm).holds env ↔ (rTerm.eval env).testBit 0 = symMark := by
  cases symMark with
  | false => exact readZeroForm_holds rTerm env ht24
  | true => exact readOneForm_holds rTerm env ht24

theorem markedBeepAt_iff_numRun (M : Machine) (qMark : Nat) (symMark : Bool) (t : Nat) :
    MarkedBeepAt M qMark symMark t ↔
      (numRun M t).s = qMark + 1 ∧ (numRun M t).r.testBit 0 = symMark := by
  unfold MarkedBeepAt
  have hrep := numRun_represents M t
  have hs : (run M t).state = some qMark ↔ (numRun M t).s = qMark + 1 := by
    rw [← optStateNat_eq_succ_iff, hrep.1]
  have hr0 : (numRun M t).r.testBit 0 = (run M t).tape (run M t).head := by
    simpa using hrep.2.2 0
  rw [hs, hr0]

def numStepMarked4 (M : Machine) (qMark : Nat) (symMark : Bool) (row : NumRow4) : NumRow4 :=
  (numStep M row.1,
   row.2 + if (row.1.s == qMark + 1) && (row.1.r.testBit 0 == symMark) then 1 else 0)

def numRunMarked4 (M : Machine) (qMark : Nat) (symMark : Bool) : Nat → NumRow4
  | 0 => (initNumConfig M, 0)
  | t + 1 => numStepMarked4 M qMark symMark (numRunMarked4 M qMark symMark t)

theorem numRunMarked4_exact (M : Machine) (qMark : Nat) (symMark : Bool) (t : Nat) :
    (numRunMarked4 M qMark symMark t).1 = numRun M t ∧
    (numRunMarked4 M qMark symMark t).2 = markedBeepCount M qMark symMark t := by
  induction t with
  | zero => exact ⟨rfl, rfl⟩
  | succ t ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨by simp [numRunMarked4, numStepMarked4, numRun, h1], ?_⟩
    simp only [numRunMarked4, numStepMarked4, h1, h2]
    by_cases hb : MarkedBeepAt M qMark symMark t
    · obtain ⟨hs, hr⟩ := (markedBeepAt_iff_numRun M qMark symMark t).mp hb
      have hcond : (((numRun M t).s == qMark + 1) && ((numRun M t).r.testBit 0 == symMark)) = true := by
        simp [hs, hr]
      rw [if_pos hcond, markedBeepCount_succ_of_beep hb]
    · have hcond : ¬ (((numRun M t).s == qMark + 1) && ((numRun M t).r.testBit 0 == symMark)) = true := by
        intro ht
        simp only [Bool.and_eq_true, beq_iff_eq] at ht
        exact hb ((markedBeepAt_iff_numRun M qMark symMark t).mpr ht)
      rw [if_neg hcond, markedBeepCount_succ_of_not_beep hb, Nat.add_zero]

theorem markedCountStepForm_exact (qMark : Nat) (symMark : Bool) (env : Env)
    (s0 r0 k0 k1 : Nat)
    (hs0 : env 12 = s0) (hr0 : env 14 = r0) (hk0 : env 15 = k0) (hk1 : env 19 = k1) :
    (markedCountStepForm qMark symMark).holds env ↔
      k1 = k0 + (if (s0 == qMark + 1) && (r0.testBit 0 == symMark) then 1 else 0) := by
  unfold markedCountStepForm
  rw [disjList_holds]
  have hr_sym : (readSymForm symMark (.var 14)).holds env ↔ r0.testBit 0 = symMark := by
    simpa [Term.eval, hr0] using readSymForm_holds symMark (.var 14) env (by simp [Term.vars])
  have hr_not : (readSymForm (!symMark) (.var 14)).holds env ↔ r0.testBit 0 = !symMark := by
    simpa [Term.eval, hr0] using readSymForm_holds (!symMark) (.var 14) env (by simp [Term.vars])
  constructor
  · rintro ⟨f, hmem, hf⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · rw [and_holds, and_holds] at hf
      obtain ⟨⟨heqs, hbit⟩, heqk⟩ := hf
      rw [hr_sym] at hbit
      simp only [Form.holds, Term.eval, eval_num, hs0, hk0, hk1] at heqs heqk
      have hc : ((s0 == qMark + 1) && (r0.testBit 0 == symMark)) = true := by
        simp [heqs, hbit]
      rw [if_pos hc]
      exact heqk
    · rw [and_holds] at hf
      obtain ⟨hlts, heqk⟩ := hf
      simp only [Form.holds, Term.eval, eval_num, hs0, hk0, hk1] at hlts heqk
      have hc : ¬ ((s0 == qMark + 1) && (r0.testBit 0 == symMark)) = true := by
        simp only [Bool.and_eq_true, beq_iff_eq]; omega
      rw [if_neg hc, Nat.add_zero]
      exact heqk
    · rw [and_holds] at hf
      obtain ⟨hlts, heqk⟩ := hf
      simp only [Form.holds, Term.eval, eval_num, hs0, hk0, hk1] at hlts heqk
      have hc : ¬ ((s0 == qMark + 1) && (r0.testBit 0 == symMark)) = true := by
        simp only [Bool.and_eq_true, beq_iff_eq]; omega
      rw [if_neg hc, Nat.add_zero]
      exact heqk
    · rw [and_holds] at hf
      obtain ⟨hbit, heqk⟩ := hf
      rw [hr_not] at hbit
      simp only [Form.holds, Term.eval, hk0, hk1] at heqk
      have hc : ¬ ((s0 == qMark + 1) && (r0.testBit 0 == symMark)) = true := by
        simp only [Bool.and_eq_true, beq_iff_eq]
        rintro ⟨_, hsym⟩
        rw [hbit] at hsym
        cases symMark <;> cases hsym
      rw [if_neg hc, Nat.add_zero]
      exact heqk
  · intro heqk
    by_cases hc : ((s0 == qMark + 1) && (r0.testBit 0 == symMark)) = true
    · rw [if_pos hc] at heqk
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      refine ⟨_, .head _, ?_⟩
      rw [and_holds, and_holds, hr_sym]
      simp only [Form.holds, Term.eval, eval_num, hs0, hk0, hk1]
      exact ⟨hc, heqk⟩
    · rw [if_neg hc, Nat.add_zero] at heqk
      by_cases hs_eq : s0 = qMark + 1
      · have hbit_not : r0.testBit 0 = !symMark := by
          cases htb : r0.testBit 0 <;> cases symMark
          · exfalso; apply hc; simp [hs_eq, htb]
          · rfl
          · rfl
          · exfalso; apply hc; simp [hs_eq, htb]
        refine ⟨_, .tail _ (.tail _ (.tail _ (.head _))), ?_⟩
        rw [and_holds, hr_not]
        simp only [Form.holds, Term.eval, hk0, hk1]
        exact ⟨hbit_not, heqk⟩
      · by_cases hslt : s0 < qMark + 1
        · refine ⟨_, .tail _ (.head _), ?_⟩
          rw [and_holds]
          simp only [Form.holds, Term.eval, eval_num, hs0, hk0, hk1]
          exact ⟨hslt, heqk⟩
        · refine ⟨_, .tail _ (.tail _ (.head _)), ?_⟩
          rw [and_holds]
          simp only [Form.holds, Term.eval, eval_num, hs0, hk0, hk1]
          exact ⟨by omega, heqk⟩

theorem markedBeepAtForm_term_exact (M : Machine) (qMark : Nat) (symMark : Bool) (tTerm : Term)
    (ht : ∀ v ∈ tTerm.vars, v < 2) (env : Env) :
    (markedBeepAtForm M qMark symMark tTerm).holds env ↔
      MarkedBeepAt M qMark symMark (tTerm.eval env) := by
  let t := tTerm.eval env
  have ht_upd (e : Env) (x val : Nat) (hx : 2 ≤ x) :
      tTerm.eval (e.update x val) = tTerm.eval e :=
    eval_update_of_vars_lt e tTerm 2 x val ht hx
  have ht_not10 : 10 ∉ tTerm.vars := by intro hm; have := ht 10 hm; omega
  have ht_not11 : 11 ∉ tTerm.vars := by intro hm; have := ht 11 hm; omega
  let rowBndTerm := Term.add (.num (M.table.length + 2))
    (.add (.num 1) (.mul (.succ tTerm)
      (.add (.num 1) (.add (.var 3) (.add (.var 5) (.var 7))))))
  have hrowBnd_not (k : Nat) (hk : 10 ≤ k) : k ∉ rowBndTerm.vars := by
    simp only [rowBndTerm, Term.vars, vars_num, List.nil_append,
               List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    intro hm
    rcases hm with hm | rfl | rfl | rfl
    · have := ht k hm; omega
    · omega
    · omega
    · omega
  unfold markedBeepAtForm
  rw [ex_holds]; simp only [ex_holds]
  constructor
  · rintro ⟨bs, cs, bl, cl, br, cr, hbody⟩
    let e0 := (((((env.update 2 bs).update 3 cs).update 4 bl).update 5 cl).update 6 br).update 7 cr
    have he0 : e0 2 = bs ∧ e0 3 = cs ∧ e0 4 = bl ∧ e0 5 = cl ∧ e0 6 = br ∧ e0 7 = cr := by
      simp [e0, Env.update]
    rcases he0 with ⟨he2, he3, he4, he5, he6, he7⟩
    have ht_e0 : tTerm.eval e0 = t := by
      dsimp [e0, t]
      rw [ht_upd _ 7 _ (by decide), ht_upd _ 6 _ (by decide), ht_upd _ 5 _ (by decide),
          ht_upd _ 4 _ (by decide), ht_upd _ 3 _ (by decide), ht_upd _ 2 _ (by decide)]
    change (conjList _).holds e0 at hbody
    rw [conjList3_holds] at hbody
    obtain ⟨hinit, hsteps, hfinal⟩ := hbody
    rw [conjList3_holds] at hinit
    rw [betaForm_exact e0 _ _ _ _ (by simp [Term.vars]) (by simp [Term.vars])
          (by simp [Term.vars]) (by simp [vars_num]),
        betaForm_exact e0 _ _ _ _ (by simp [Term.vars]) (by simp [Term.vars])
          (by simp [Term.vars]) (by simp [Term.vars]),
        betaForm_exact e0 _ _ _ _ (by simp [Term.vars]) (by simp [Term.vars])
          (by simp [Term.vars]) (by simp [Term.vars])] at hinit
    simp only [Term.eval, eval_num, he2, he3, he4, he5, he6, he7, betaSlot_exact] at hinit
    let dec3 (i : Nat) : NumConfig :=
      ⟨bs % (1 + (i + 1) * cs), bl % (1 + (i + 1) * cl), br % (1 + (i + 1) * cr)⟩
    have hdec0 : dec3 0 = numRun M 0 := by
      obtain ⟨hs0, hl0, hr0⟩ := hinit
      dsimp [dec3, numRun, initNumConfig]
      rw [← hs0, ← hl0, ← hr0]
    rw [bAll_holds e0 10 _ _ ht_not10] at hsteps
    simp only [ht_e0] at hsteps
    have hdec_step : ∀ i < t, dec3 (i + 1) = numStep M (dec3 i) := by
      intro i hi
      have hsi := hsteps i hi
      rw [bEx_holds _ 12 _ _ (hrowBnd_not 12 (by decide))] at hsi; obtain ⟨s0, _, hsi⟩ := hsi
      rw [bEx_holds _ 13 _ _ (hrowBnd_not 13 (by decide))] at hsi; obtain ⟨l0, _, hsi⟩ := hsi
      rw [bEx_holds _ 14 _ _ (hrowBnd_not 14 (by decide))] at hsi; obtain ⟨r0, _, hsi⟩ := hsi
      rw [bEx_holds _ 16 _ _ (hrowBnd_not 16 (by decide))] at hsi; obtain ⟨s1, _, hsi⟩ := hsi
      rw [bEx_holds _ 17 _ _ (hrowBnd_not 17 (by decide))] at hsi; obtain ⟨l1, _, hsi⟩ := hsi
      rw [bEx_holds _ 18 _ _ (hrowBnd_not 18 (by decide))] at hsi; obtain ⟨r1, _, hsi⟩ := hsi
      let ei := ((((((e0.update 10 i).update 12 s0).update 13 l0).update 14 r0).update 16 s1).update 17 l1).update 18 r1
      change (conjList _).holds ei at hsi
      rw [conjList3_holds] at hsi
      obtain ⟨hdec_i, hdec_i1, hstep⟩ := hsi
      rw [conjList3_holds] at hdec_i hdec_i1
      rw [betaForm_exact ei _ _ _ _ (by simp [Term.vars]) (by simp [Term.vars])
            (by simp [Term.vars]) (by simp [Term.vars]),
          betaForm_exact ei _ _ _ _ (by simp [Term.vars]) (by simp [Term.vars])
            (by simp [Term.vars]) (by simp [Term.vars]),
          betaForm_exact ei _ _ _ _ (by simp [Term.vars]) (by simp [Term.vars])
            (by simp [Term.vars]) (by simp [Term.vars])] at hdec_i
      rw [betaForm_exact ei _ _ _ _ (by simp [Term.vars]) (by simp [Term.vars])
            (by simp [Term.vars]) (by simp [Term.vars]),
          betaForm_exact ei _ _ _ _ (by simp [Term.vars]) (by simp [Term.vars])
            (by simp [Term.vars]) (by simp [Term.vars]),
          betaForm_exact ei _ _ _ _ (by simp [Term.vars]) (by simp [Term.vars])
            (by simp [Term.vars]) (by simp [Term.vars])] at hdec_i1
      have hei_vals : ei 2 = bs ∧ ei 3 = cs ∧ ei 4 = bl ∧ ei 5 = cl ∧ ei 6 = br ∧ ei 7 = cr ∧
          ei 10 = i ∧ ei 12 = s0 ∧ ei 13 = l0 ∧ ei 14 = r0 ∧ ei 16 = s1 ∧ ei 17 = l1 ∧ ei 18 = r1 := by
        simp [ei, e0, Env.update]
      rcases hei_vals with ⟨h2, h3, h4, h5, h6, h7, h10, h12, h13, h14, h16, h17, h18⟩
      simp only [Term.eval, h2, h3, h4, h5, h6, h7, h10, h12, h13, h14, h16, h17, h18,
                 betaSlot_exact] at hdec_i hdec_i1
      have hnc0 : (⟨s0, l0, r0⟩ : NumConfig) = dec3 i := by
        simp [dec3, hdec_i.1, hdec_i.2.1, hdec_i.2.2]
      have hnc1 : (⟨s1, l1, r1⟩ : NumConfig) = dec3 (i + 1) := by
        simp [dec3, hdec_i1.1, hdec_i1.2.1, hdec_i1.2.2]
      have hst := (stepForm3_exact M ei ⟨s0, l0, r0⟩ ⟨s1, l1, r1⟩ h12 h13 h14 h16 h17 h18).mp hstep
      rw [hnc0, hnc1] at hst
      exact hst
    have hdec_all : ∀ i ≤ t, dec3 i = numRun M i := by
      intro i hi
      induction i with
      | zero => exact hdec0
      | succ i ih => rw [hdec_step i (by omega), ih (by omega), numRun]
    rw [bEx_holds _ 12 _ _ (hrowBnd_not 12 (by decide))] at hfinal; obtain ⟨sf, _, hfinal⟩ := hfinal
    rw [bEx_holds _ 13 _ _ (hrowBnd_not 13 (by decide))] at hfinal; obtain ⟨lf, _, hfinal⟩ := hfinal
    rw [bEx_holds _ 14 _ _ (hrowBnd_not 14 (by decide))] at hfinal; obtain ⟨rf, _, hfinal⟩ := hfinal
    let ef := ((e0.update 12 sf).update 13 lf).update 14 rf
    change (conjList _).holds ef at hfinal
    rw [conjList3_holds] at hfinal
    obtain ⟨hdec_t, hsf_eq, hrf_sym⟩ := hfinal
    rw [conjList3_holds] at hdec_t
    have ht_ef : tTerm.eval ef = t := by
      dsimp [ef]
      rw [ht_upd _ 14 _ (by decide), ht_upd _ 13 _ (by decide), ht_upd _ 12 _ (by decide), ht_e0]
    rw [betaForm_exact ef _ _ _ _ (by simp [Term.vars]) (by simp [Term.vars]) ht_not11 (by simp [Term.vars]),
        betaForm_exact ef _ _ _ _ (by simp [Term.vars]) (by simp [Term.vars]) ht_not11 (by simp [Term.vars]),
        betaForm_exact ef _ _ _ _ (by simp [Term.vars]) (by simp [Term.vars]) ht_not11 (by simp [Term.vars])] at hdec_t
    have hef_vals : ef 2 = bs ∧ ef 3 = cs ∧ ef 4 = bl ∧ ef 5 = cl ∧ ef 6 = br ∧ ef 7 = cr ∧
        ef 12 = sf ∧ ef 13 = lf ∧ ef 14 = rf := by
      simp [ef, e0, Env.update]
    rcases hef_vals with ⟨hf2, hf3, hf4, hf5, hf6, hf7, hf12, hf13, hf14⟩
    simp only [Term.eval, ht_ef, hf2, hf3, hf4, hf5, hf6, hf7, hf12, hf13, hf14, betaSlot_exact] at hdec_t
    simp only [Form.holds, Term.eval, eval_num, hf12] at hsf_eq
    rw [readSymForm_holds symMark (.var 14) ef (by simp [Term.vars])] at hrf_sym
    simp only [Term.eval, hf14] at hrf_sym
    have hnc_t : (⟨sf, lf, rf⟩ : NumConfig) = numRun M t := by
      rw [← hdec_all t (Nat.le_refl _)]
      simp [dec3, hdec_t.1, hdec_t.2.1, hdec_t.2.2]
    rw [markedBeepAt_iff_numRun, ← hnc_t]
    exact ⟨hsf_eq, hrf_sym⟩
  · intro hbeep
    obtain ⟨hs_final, hr_final⟩ := (markedBeepAt_iff_numRun M qMark symMark t).mp hbeep
    obtain ⟨bs, cs, hbs⟩ := finiteBeta (fun i => (numRun M i).s) t
    obtain ⟨bl, cl, hbl⟩ := finiteBeta (fun i => (numRun M i).l) t
    obtain ⟨br, cr, hbr⟩ := finiteBeta (fun i => (numRun M i).r) t
    refine ⟨bs, cs, bl, cl, br, cr, ?_⟩
    let e0 := (((((env.update 2 bs).update 3 cs).update 4 bl).update 5 cl).update 6 br).update 7 cr
    have he0 : e0 2 = bs ∧ e0 3 = cs ∧ e0 4 = bl ∧ e0 5 = cl ∧ e0 6 = br ∧ e0 7 = cr := by
      simp [e0, Env.update]
    rcases he0 with ⟨he2, he3, he4, he5, he6, he7⟩
    have ht_e0 : tTerm.eval e0 = t := by
      dsimp [e0, t]
      rw [ht_upd _ 7 _ (by decide), ht_upd _ 6 _ (by decide), ht_upd _ 5 _ (by decide),
          ht_upd _ 4 _ (by decide), ht_upd _ 3 _ (by decide), ht_upd _ 2 _ (by decide)]
    let B := (M.table.length + 2) + (1 + (t + 1) * (1 + (cs + (cl + cr))))
    have hbnd_row (j : Nat) (hj : j ≤ t) :
        (numRun M j).s < B ∧ (numRun M j).l < B ∧ (numRun M j).r < B := by
      have hsj := (hbs j hj).1
      have hlj := (hbl j hj).1
      have hrj := (hbr j hj).1
      have hmul (c : Nat) (hc : c ≤ 1 + (cs + (cl + cr))) :
          (j + 1) * c ≤ (t + 1) * (1 + (cs + (cl + cr))) :=
        Nat.mul_le_mul (by omega) hc
      have h1 := hmul cs (by omega)
      have h2 := hmul cl (by omega)
      have h3 := hmul cr (by omega)
      dsimp [B]
      exact ⟨by omega, by omega, by omega⟩
    have hrowBnd_e0 : rowBndTerm.eval e0 = B := by
      simp [rowBndTerm, B, Term.eval, eval_num, he3, he5, he7, ht_e0]
    have hbnd_upd : ∀ {e : Env}, rowBndTerm.eval e = B →
        ∀ {x v : Nat}, 10 ≤ x → rowBndTerm.eval (e.update x v) = B := by
      intro e he x v hx
      rw [eval_update_of_not_mem e rowBndTerm x v (hrowBnd_not x hx), he]
    change (conjList _).holds e0
    rw [conjList3_holds]
    refine ⟨?_, ?_, ?_⟩
    · rw [conjList3_holds]
      rw [betaForm_exact e0 _ _ _ _ (by simp [Term.vars]) (by simp [Term.vars])
            (by simp [Term.vars]) (by simp [vars_num]),
          betaForm_exact e0 _ _ _ _ (by simp [Term.vars]) (by simp [Term.vars])
            (by simp [Term.vars]) (by simp [Term.vars]),
          betaForm_exact e0 _ _ _ _ (by simp [Term.vars]) (by simp [Term.vars])
            (by simp [Term.vars]) (by simp [Term.vars])]
      simp only [Term.eval, eval_num, he2, he3, he4, he5, he6, he7]
      exact ⟨hbs 0 (by omega), hbl 0 (by omega), hbr 0 (by omega)⟩
    · rw [bAll_holds e0 10 _ _ ht_not10]
      simp only [ht_e0]
      intro i hi
      obtain ⟨hs0, hl0, hr0⟩ := hbnd_row i (by omega)
      obtain ⟨hs1, hl1, hr1⟩ := hbnd_row (i + 1) (by omega)
      have hb10 := hbnd_upd hrowBnd_e0 (x := 10) (v := i) (by decide)
      rw [bEx_holds _ 12 _ _ (hrowBnd_not 12 (by decide))]
      refine ⟨(numRun M i).s, by rw [hb10]; exact hs0, ?_⟩
      have hb12 := hbnd_upd hb10 (x := 12) (v := (numRun M i).s) (by decide)
      rw [bEx_holds _ 13 _ _ (hrowBnd_not 13 (by decide))]
      refine ⟨(numRun M i).l, by rw [hb12]; exact hl0, ?_⟩
      have hb13 := hbnd_upd hb12 (x := 13) (v := (numRun M i).l) (by decide)
      rw [bEx_holds _ 14 _ _ (hrowBnd_not 14 (by decide))]
      refine ⟨(numRun M i).r, by rw [hb13]; exact hr0, ?_⟩
      have hb14 := hbnd_upd hb13 (x := 14) (v := (numRun M i).r) (by decide)
      rw [bEx_holds _ 16 _ _ (hrowBnd_not 16 (by decide))]
      refine ⟨(numRun M (i + 1)).s, by rw [hb14]; exact hs1, ?_⟩
      have hb16 := hbnd_upd hb14 (x := 16) (v := (numRun M (i + 1)).s) (by decide)
      rw [bEx_holds _ 17 _ _ (hrowBnd_not 17 (by decide))]
      refine ⟨(numRun M (i + 1)).l, by rw [hb16]; exact hl1, ?_⟩
      have hb17 := hbnd_upd hb16 (x := 17) (v := (numRun M (i + 1)).l) (by decide)
      rw [bEx_holds _ 18 _ _ (hrowBnd_not 18 (by decide))]
      refine ⟨(numRun M (i + 1)).r, by rw [hb17]; exact hr1, ?_⟩
      let ei := ((((((e0.update 10 i).update 12 (numRun M i).s).update 13 (numRun M i).l).update 14 (numRun M i).r).update 16 (numRun M (i + 1)).s).update 17 (numRun M (i + 1)).l).update 18 (numRun M (i + 1)).r
      change (conjList _).holds ei
      rw [conjList3_holds]
      have hei_vals : ei 2 = bs ∧ ei 3 = cs ∧ ei 4 = bl ∧ ei 5 = cl ∧ ei 6 = br ∧ ei 7 = cr ∧
          ei 10 = i ∧ ei 12 = (numRun M i).s ∧ ei 13 = (numRun M i).l ∧ ei 14 = (numRun M i).r ∧
          ei 16 = (numRun M (i + 1)).s ∧ ei 17 = (numRun M (i + 1)).l ∧ ei 18 = (numRun M (i + 1)).r := by
        simp [ei, e0, Env.update]
      rcases hei_vals with ⟨h2, h3, h4, h5, h6, h7, h10, h12, h13, h14, h16, h17, h18⟩
      refine ⟨?_, ?_, ?_⟩
      · rw [conjList3_holds,
            betaForm_exact ei _ _ _ _ (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]),
            betaForm_exact ei _ _ _ _ (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]),
            betaForm_exact ei _ _ _ _ (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])]
        simp only [Term.eval, h2, h3, h4, h5, h6, h7, h10, h12, h13, h14]
        exact ⟨hbs i (by omega), hbl i (by omega), hbr i (by omega)⟩
      · rw [conjList3_holds,
            betaForm_exact ei _ _ _ _ (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]),
            betaForm_exact ei _ _ _ _ (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]),
            betaForm_exact ei _ _ _ _ (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])]
        simp only [Term.eval, h2, h3, h4, h5, h6, h7, h10, h16, h17, h18]
        exact ⟨hbs (i + 1) (by omega), hbl (i + 1) (by omega), hbr (i + 1) (by omega)⟩
      · exact (stepForm3_exact M ei (numRun M i) (numRun M (i + 1))
          h12 h13 h14 h16 h17 h18).mpr rfl
    · obtain ⟨hsf, hlf, hrf⟩ := hbnd_row t (Nat.le_refl _)
      rw [bEx_holds _ 12 _ _ (hrowBnd_not 12 (by decide))]
      refine ⟨(numRun M t).s, by rw [hrowBnd_e0]; exact hsf, ?_⟩
      have hb12 := hbnd_upd hrowBnd_e0 (x := 12) (v := (numRun M t).s) (by decide)
      rw [bEx_holds _ 13 _ _ (hrowBnd_not 13 (by decide))]
      refine ⟨(numRun M t).l, by rw [hb12]; exact hlf, ?_⟩
      have hb13 := hbnd_upd hb12 (x := 13) (v := (numRun M t).l) (by decide)
      rw [bEx_holds _ 14 _ _ (hrowBnd_not 14 (by decide))]
      refine ⟨(numRun M t).r, by rw [hb13]; exact hrf, ?_⟩
      let ef := ((e0.update 12 (numRun M t).s).update 13 (numRun M t).l).update 14 (numRun M t).r
      change (conjList _).holds ef
      rw [conjList3_holds]
      have ht_ef : tTerm.eval ef = t := by
        dsimp [ef]
        rw [ht_upd _ 14 _ (by decide), ht_upd _ 13 _ (by decide), ht_upd _ 12 _ (by decide), ht_e0]
      have hef_vals : ef 2 = bs ∧ ef 3 = cs ∧ ef 4 = bl ∧ ef 5 = cl ∧ ef 6 = br ∧ ef 7 = cr ∧
          ef 12 = (numRun M t).s ∧ ef 13 = (numRun M t).l ∧ ef 14 = (numRun M t).r := by
        simp [ef, e0, Env.update]
      rcases hef_vals with ⟨hf2, hf3, hf4, hf5, hf6, hf7, hf12, hf13, hf14⟩
      refine ⟨?_, ?_, ?_⟩
      · rw [conjList3_holds,
            betaForm_exact ef _ _ _ _ (by simp [Term.vars]) (by simp [Term.vars]) ht_not11 (by simp [Term.vars]),
            betaForm_exact ef _ _ _ _ (by simp [Term.vars]) (by simp [Term.vars]) ht_not11 (by simp [Term.vars]),
            betaForm_exact ef _ _ _ _ (by simp [Term.vars]) (by simp [Term.vars]) ht_not11 (by simp [Term.vars])]
        simp only [Term.eval, ht_ef, hf2, hf3, hf4, hf5, hf6, hf7, hf12, hf13, hf14]
        exact ⟨hbs t (Nat.le_refl _), hbl t (Nat.le_refl _), hbr t (Nat.le_refl _)⟩
      · simp only [Form.holds, Term.eval, eval_num, hf12]
        exact hs_final
      · rw [readSymForm_holds symMark (.var 14) ef (by simp [Term.vars])]
        simpa [Term.eval, hf14] using hr_final

theorem markedSeenByForm_term_exact (M : Machine) (qMark : Nat) (symMark : Bool)
    (nTerm tTerm : Term)
    (hn : ∀ v ∈ nTerm.vars, v < 2) (ht : ∀ v ∈ tTerm.vars, v < 2) (env : Env) :
    (markedSeenByForm M qMark symMark nTerm tTerm).holds env ↔
      nTerm.eval env < markedBeepCount M qMark symMark (tTerm.eval env) := by
  let n := nTerm.eval env
  let t := tTerm.eval env
  have hn_upd (e : Env) (x val : Nat) (hx : 2 ≤ x) :
      nTerm.eval (e.update x val) = nTerm.eval e :=
    eval_update_of_vars_lt e nTerm 2 x val hn hx
  have ht_upd (e : Env) (x val : Nat) (hx : 2 ≤ x) :
      tTerm.eval (e.update x val) = tTerm.eval e :=
    eval_update_of_vars_lt e tTerm 2 x val ht hx
  have ht_not10 : 10 ∉ tTerm.vars := by intro hm; have := ht 10 hm; omega
  have ht_not11 : 11 ∉ tTerm.vars := by intro hm; have := ht 11 hm; omega
  let rowBndTerm := Term.add (.num (M.table.length + 2))
    (.add (.num 1) (.mul (.succ tTerm)
      (.add (.num 1) (.add (.var 3) (.add (.var 5) (.add (.var 7) (.var 9)))))))
  have hrowBnd_not (k : Nat) (hk : 10 ≤ k) : k ∉ rowBndTerm.vars := by
    simp only [rowBndTerm, Term.vars, vars_num, List.nil_append,
               List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    intro hm
    rcases hm with hm | rfl | rfl | rfl | rfl
    · have := ht k hm; omega
    · omega
    · omega
    · omega
    · omega
  unfold markedSeenByForm
  rw [ex_holds]; simp only [ex_holds]
  constructor
  · rintro ⟨bs, cs, bl, cl, br, cr, bk, ck, hbody⟩
    let e0 := (((((((env.update 2 bs).update 3 cs).update 4 bl).update 5 cl).update 6 br).update 7 cr).update 8 bk).update 9 ck
    have he0 : e0 2 = bs ∧ e0 3 = cs ∧ e0 4 = bl ∧ e0 5 = cl ∧ e0 6 = br ∧ e0 7 = cr ∧ e0 8 = bk ∧ e0 9 = ck := by
      simp [e0, Env.update]
    rcases he0 with ⟨he2, he3, he4, he5, he6, he7, he8, he9⟩
    have ht_e0 : tTerm.eval e0 = t := by
      dsimp [e0, t]
      rw [ht_upd _ 9 _ (by decide), ht_upd _ 8 _ (by decide), ht_upd _ 7 _ (by decide),
          ht_upd _ 6 _ (by decide), ht_upd _ 5 _ (by decide), ht_upd _ 4 _ (by decide),
          ht_upd _ 3 _ (by decide), ht_upd _ 2 _ (by decide)]
    have hn_e0 : nTerm.eval e0 = n := by
      dsimp [e0, n]
      rw [hn_upd _ 9 _ (by decide), hn_upd _ 8 _ (by decide), hn_upd _ 7 _ (by decide),
          hn_upd _ 6 _ (by decide), hn_upd _ 5 _ (by decide), hn_upd _ 4 _ (by decide),
          hn_upd _ 3 _ (by decide), hn_upd _ 2 _ (by decide)]
    change (conjList _).holds e0 at hbody
    rw [conjList3_holds] at hbody
    obtain ⟨hinit, hsteps, hfinal⟩ := hbody
    rw [conjList4_holds] at hinit
    rw [betaForm_exact e0 _ _ _ _ (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [vars_num]),
        betaForm_exact e0 _ _ _ _ (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]),
        betaForm_exact e0 _ _ _ _ (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]),
        betaForm_exact e0 _ _ _ _ (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])] at hinit
    simp only [Term.eval, eval_num, he2, he3, he4, he5, he6, he7, he8, he9, betaSlot_exact] at hinit
    let dec4 (i : Nat) : NumRow4 :=
      (⟨bs % (1 + (i + 1) * cs), bl % (1 + (i + 1) * cl), br % (1 + (i + 1) * cr)⟩,
       bk % (1 + (i + 1) * ck))
    have hdec0 : dec4 0 = numRunMarked4 M qMark symMark 0 := by
      obtain ⟨hs0, hl0, hr0, hk0⟩ := hinit
      dsimp [dec4, numRunMarked4, initNumConfig]
      rw [← hs0, ← hl0, ← hr0, ← hk0]
    rw [bAll_holds e0 10 _ _ ht_not10] at hsteps
    simp only [ht_e0] at hsteps
    have hdec_step : ∀ i < t, dec4 (i + 1) = numStepMarked4 M qMark symMark (dec4 i) := by
      intro i hi
      have hsi := hsteps i hi
      rw [bEx_holds _ 12 _ _ (hrowBnd_not 12 (by decide))] at hsi; obtain ⟨s0, _, hsi⟩ := hsi
      rw [bEx_holds _ 13 _ _ (hrowBnd_not 13 (by decide))] at hsi; obtain ⟨l0, _, hsi⟩ := hsi
      rw [bEx_holds _ 14 _ _ (hrowBnd_not 14 (by decide))] at hsi; obtain ⟨r0, _, hsi⟩ := hsi
      rw [bEx_holds _ 15 _ _ (hrowBnd_not 15 (by decide))] at hsi; obtain ⟨k0, _, hsi⟩ := hsi
      rw [bEx_holds _ 16 _ _ (hrowBnd_not 16 (by decide))] at hsi; obtain ⟨s1, _, hsi⟩ := hsi
      rw [bEx_holds _ 17 _ _ (hrowBnd_not 17 (by decide))] at hsi; obtain ⟨l1, _, hsi⟩ := hsi
      rw [bEx_holds _ 18 _ _ (hrowBnd_not 18 (by decide))] at hsi; obtain ⟨r1, _, hsi⟩ := hsi
      rw [bEx_holds _ 19 _ _ (hrowBnd_not 19 (by decide))] at hsi; obtain ⟨k1, _, hsi⟩ := hsi
      let ei := ((((((((e0.update 10 i).update 12 s0).update 13 l0).update 14 r0).update 15 k0).update 16 s1).update 17 l1).update 18 r1).update 19 k1
      change (conjList _).holds ei at hsi
      rw [conjList4_holds] at hsi
      obtain ⟨hdec_i, hdec_i1, hstep, hcnt⟩ := hsi
      rw [conjList4_holds] at hdec_i hdec_i1
      rw [betaForm_exact ei _ _ _ _ (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]),
          betaForm_exact ei _ _ _ _ (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]),
          betaForm_exact ei _ _ _ _ (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]),
          betaForm_exact ei _ _ _ _ (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])] at hdec_i
      rw [betaForm_exact ei _ _ _ _ (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]),
          betaForm_exact ei _ _ _ _ (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]),
          betaForm_exact ei _ _ _ _ (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]),
          betaForm_exact ei _ _ _ _ (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])] at hdec_i1
      have hei_vals : ei 2 = bs ∧ ei 3 = cs ∧ ei 4 = bl ∧ ei 5 = cl ∧ ei 6 = br ∧ ei 7 = cr ∧
          ei 8 = bk ∧ ei 9 = ck ∧ ei 10 = i ∧ ei 12 = s0 ∧ ei 13 = l0 ∧ ei 14 = r0 ∧ ei 15 = k0 ∧
          ei 16 = s1 ∧ ei 17 = l1 ∧ ei 18 = r1 ∧ ei 19 = k1 := by
        simp [ei, e0, Env.update]
      rcases hei_vals with ⟨h2, h3, h4, h5, h6, h7, h8, h9, h10, h12, h13, h14, h15, h16, h17, h18, h19⟩
      simp only [Term.eval, h2, h3, h4, h5, h6, h7, h8, h9, h10, h12, h13, h14, h15, h16, h17, h18, h19,
                 betaSlot_exact] at hdec_i hdec_i1
      have hnc : (⟨s1, l1, r1⟩ : NumConfig) = numStep M ⟨s0, l0, r0⟩ :=
        (stepForm3_exact M ei ⟨s0, l0, r0⟩ ⟨s1, l1, r1⟩ h12 h13 h14 h16 h17 h18).mp hstep
      have hkc := (markedCountStepForm_exact qMark symMark ei s0 r0 k0 k1 h12 h14 h15 h19).mp hcnt
      have hrow0 : ((⟨s0, l0, r0⟩, k0) : NumRow4) = dec4 i := by
        simp [dec4, hdec_i.1, hdec_i.2.1, hdec_i.2.2.1, hdec_i.2.2.2]
      have hrow1 : ((⟨s1, l1, r1⟩, k1) : NumRow4) = dec4 (i + 1) := by
        simp [dec4, hdec_i1.1, hdec_i1.2.1, hdec_i1.2.2.1, hdec_i1.2.2.2]
      rw [← hrow1, ← hrow0]
      unfold numStepMarked4
      dsimp only
      rw [← hnc, hkc]
    have hdec_all : ∀ i ≤ t, dec4 i = numRunMarked4 M qMark symMark i := by
      intro i hi
      induction i with
      | zero => exact hdec0
      | succ i ih => rw [hdec_step i (by omega), ih (by omega), numRunMarked4]
    rw [bEx_holds _ 12 _ _ (hrowBnd_not 12 (by decide))] at hfinal; obtain ⟨sf, _, hfinal⟩ := hfinal
    rw [bEx_holds _ 13 _ _ (hrowBnd_not 13 (by decide))] at hfinal; obtain ⟨lf, _, hfinal⟩ := hfinal
    rw [bEx_holds _ 14 _ _ (hrowBnd_not 14 (by decide))] at hfinal; obtain ⟨rf, _, hfinal⟩ := hfinal
    rw [bEx_holds _ 15 _ _ (hrowBnd_not 15 (by decide))] at hfinal; obtain ⟨kf, _, hfinal⟩ := hfinal
    let ef := (((e0.update 12 sf).update 13 lf).update 14 rf).update 15 kf
    change (Form.and _ _).holds ef at hfinal
    rw [and_holds, conjList4_holds] at hfinal
    obtain ⟨hdec_t, hnlt⟩ := hfinal
    have ht_ef : tTerm.eval ef = t := by
      dsimp [ef]
      rw [ht_upd _ 15 _ (by decide), ht_upd _ 14 _ (by decide),
          ht_upd _ 13 _ (by decide), ht_upd _ 12 _ (by decide), ht_e0]
    have hn_ef : nTerm.eval ef = n := by
      dsimp [ef]
      rw [hn_upd _ 15 _ (by decide), hn_upd _ 14 _ (by decide),
          hn_upd _ 13 _ (by decide), hn_upd _ 12 _ (by decide), hn_e0]
    rw [betaForm_exact ef _ _ _ _ (by simp [Term.vars]) (by simp [Term.vars]) ht_not11 (by simp [Term.vars]),
        betaForm_exact ef _ _ _ _ (by simp [Term.vars]) (by simp [Term.vars]) ht_not11 (by simp [Term.vars]),
        betaForm_exact ef _ _ _ _ (by simp [Term.vars]) (by simp [Term.vars]) ht_not11 (by simp [Term.vars]),
        betaForm_exact ef _ _ _ _ (by simp [Term.vars]) (by simp [Term.vars]) ht_not11 (by simp [Term.vars])] at hdec_t
    have hef8 : ef 8 = bk := by simp [ef, e0, Env.update]
    have hef9 : ef 9 = ck := by simp [ef, e0, Env.update]
    have hef15 : ef 15 = kf := by simp [ef, e0, Env.update]
    have hkf : kf = (dec4 t).2 := by
      have hkt := hdec_t.2.2.2
      simp only [Term.eval, hef8, hef9, ht_ef, hef15, betaSlot_exact] at hkt
      exact hkt
    simp only [Form.holds, Term.eval, hn_ef, hef15] at hnlt
    rw [hkf, hdec_all t (Nat.le_refl _), (numRunMarked4_exact M qMark symMark t).2] at hnlt
    exact hnlt
  · intro hnlt
    obtain ⟨bs, cs, hbs⟩ := finiteBeta (fun i => (numRunMarked4 M qMark symMark i).1.s) t
    obtain ⟨bl, cl, hbl⟩ := finiteBeta (fun i => (numRunMarked4 M qMark symMark i).1.l) t
    obtain ⟨br, cr, hbr⟩ := finiteBeta (fun i => (numRunMarked4 M qMark symMark i).1.r) t
    obtain ⟨bk, ck, hbk⟩ := finiteBeta (fun i => (numRunMarked4 M qMark symMark i).2) t
    refine ⟨bs, cs, bl, cl, br, cr, bk, ck, ?_⟩
    let e0 := (((((((env.update 2 bs).update 3 cs).update 4 bl).update 5 cl).update 6 br).update 7 cr).update 8 bk).update 9 ck
    have he0 : e0 2 = bs ∧ e0 3 = cs ∧ e0 4 = bl ∧ e0 5 = cl ∧ e0 6 = br ∧ e0 7 = cr ∧ e0 8 = bk ∧ e0 9 = ck := by
      simp [e0, Env.update]
    rcases he0 with ⟨he2, he3, he4, he5, he6, he7, he8, he9⟩
    have ht_e0 : tTerm.eval e0 = t := by
      dsimp [e0, t]
      rw [ht_upd _ 9 _ (by decide), ht_upd _ 8 _ (by decide), ht_upd _ 7 _ (by decide),
          ht_upd _ 6 _ (by decide), ht_upd _ 5 _ (by decide), ht_upd _ 4 _ (by decide),
          ht_upd _ 3 _ (by decide), ht_upd _ 2 _ (by decide)]
    have hn_e0 : nTerm.eval e0 = n := by
      dsimp [e0, n]
      rw [hn_upd _ 9 _ (by decide), hn_upd _ 8 _ (by decide), hn_upd _ 7 _ (by decide),
          hn_upd _ 6 _ (by decide), hn_upd _ 5 _ (by decide), hn_upd _ 4 _ (by decide),
          hn_upd _ 3 _ (by decide), hn_upd _ 2 _ (by decide)]
    let B := (M.table.length + 2) + (1 + (t + 1) * (1 + (cs + (cl + (cr + ck)))))
    have hbnd_row (j : Nat) (hj : j ≤ t) :
        (numRunMarked4 M qMark symMark j).1.s < B ∧
        (numRunMarked4 M qMark symMark j).1.l < B ∧
        (numRunMarked4 M qMark symMark j).1.r < B ∧
        (numRunMarked4 M qMark symMark j).2 < B := by
      have hsj := (hbs j hj).1
      have hlj := (hbl j hj).1
      have hrj := (hbr j hj).1
      have hkj := (hbk j hj).1
      have hmul (c : Nat) (hc : c ≤ 1 + (cs + (cl + (cr + ck)))) :
          (j + 1) * c ≤ (t + 1) * (1 + (cs + (cl + (cr + ck)))) :=
        Nat.mul_le_mul (by omega) hc
      have h1 := hmul cs (by omega)
      have h2 := hmul cl (by omega)
      have h3 := hmul cr (by omega)
      have h4 := hmul ck (by omega)
      dsimp [B]
      exact ⟨by omega, by omega, by omega, by omega⟩
    have hrowBnd_e0 : rowBndTerm.eval e0 = B := by
      simp [rowBndTerm, B, Term.eval, eval_num, ht_e0, he3, he5, he7, he9]
    have hbnd_upd : ∀ {e : Env}, rowBndTerm.eval e = B →
        ∀ {x v : Nat}, 10 ≤ x → rowBndTerm.eval (e.update x v) = B := by
      intro e he x v hx
      rw [eval_update_of_not_mem e rowBndTerm x v (hrowBnd_not x hx), he]
    change (conjList _).holds e0
    rw [conjList3_holds]
    refine ⟨?_, ?_, ?_⟩
    · rw [conjList4_holds]
      rw [betaForm_exact e0 _ _ _ _ (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [vars_num]),
          betaForm_exact e0 _ _ _ _ (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]),
          betaForm_exact e0 _ _ _ _ (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]),
          betaForm_exact e0 _ _ _ _ (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])]
      simp only [Term.eval, eval_num, he2, he3, he4, he5, he6, he7, he8, he9]
      exact ⟨hbs 0 (by omega), hbl 0 (by omega), hbr 0 (by omega), hbk 0 (by omega)⟩
    · rw [bAll_holds e0 10 _ _ ht_not10]
      simp only [ht_e0]
      intro i hi
      obtain ⟨hs0, hl0, hr0, hk0⟩ := hbnd_row i (by omega)
      obtain ⟨hs1, hl1, hr1, hk1⟩ := hbnd_row (i + 1) (by omega)
      have hb10 := hbnd_upd hrowBnd_e0 (x := 10) (v := i) (by decide)
      rw [bEx_holds _ 12 _ _ (hrowBnd_not 12 (by decide))]
      refine ⟨(numRunMarked4 M qMark symMark i).1.s, by rw [hb10]; exact hs0, ?_⟩
      have hb12 := hbnd_upd hb10 (x := 12) (v := (numRunMarked4 M qMark symMark i).1.s) (by decide)
      rw [bEx_holds _ 13 _ _ (hrowBnd_not 13 (by decide))]
      refine ⟨(numRunMarked4 M qMark symMark i).1.l, by rw [hb12]; exact hl0, ?_⟩
      have hb13 := hbnd_upd hb12 (x := 13) (v := (numRunMarked4 M qMark symMark i).1.l) (by decide)
      rw [bEx_holds _ 14 _ _ (hrowBnd_not 14 (by decide))]
      refine ⟨(numRunMarked4 M qMark symMark i).1.r, by rw [hb13]; exact hr0, ?_⟩
      have hb14 := hbnd_upd hb13 (x := 14) (v := (numRunMarked4 M qMark symMark i).1.r) (by decide)
      rw [bEx_holds _ 15 _ _ (hrowBnd_not 15 (by decide))]
      refine ⟨(numRunMarked4 M qMark symMark i).2, by rw [hb14]; exact hk0, ?_⟩
      have hb15 := hbnd_upd hb14 (x := 15) (v := (numRunMarked4 M qMark symMark i).2) (by decide)
      rw [bEx_holds _ 16 _ _ (hrowBnd_not 16 (by decide))]
      refine ⟨(numRunMarked4 M qMark symMark (i + 1)).1.s, by rw [hb15]; exact hs1, ?_⟩
      have hb16 := hbnd_upd hb15 (x := 16) (v := (numRunMarked4 M qMark symMark (i + 1)).1.s) (by decide)
      rw [bEx_holds _ 17 _ _ (hrowBnd_not 17 (by decide))]
      refine ⟨(numRunMarked4 M qMark symMark (i + 1)).1.l, by rw [hb16]; exact hl1, ?_⟩
      have hb17 := hbnd_upd hb16 (x := 17) (v := (numRunMarked4 M qMark symMark (i + 1)).1.l) (by decide)
      rw [bEx_holds _ 18 _ _ (hrowBnd_not 18 (by decide))]
      refine ⟨(numRunMarked4 M qMark symMark (i + 1)).1.r, by rw [hb17]; exact hr1, ?_⟩
      have hb18 := hbnd_upd hb17 (x := 18) (v := (numRunMarked4 M qMark symMark (i + 1)).1.r) (by decide)
      rw [bEx_holds _ 19 _ _ (hrowBnd_not 19 (by decide))]
      refine ⟨(numRunMarked4 M qMark symMark (i + 1)).2, by rw [hb18]; exact hk1, ?_⟩
      let ei := ((((((((e0.update 10 i).update 12 (numRunMarked4 M qMark symMark i).1.s).update 13 (numRunMarked4 M qMark symMark i).1.l).update 14 (numRunMarked4 M qMark symMark i).1.r).update 15 (numRunMarked4 M qMark symMark i).2).update 16 (numRunMarked4 M qMark symMark (i + 1)).1.s).update 17 (numRunMarked4 M qMark symMark (i + 1)).1.l).update 18 (numRunMarked4 M qMark symMark (i + 1)).1.r).update 19 (numRunMarked4 M qMark symMark (i + 1)).2
      change (conjList _).holds ei
      rw [conjList4_holds]
      have hei_vals : ei 2 = bs ∧ ei 3 = cs ∧ ei 4 = bl ∧ ei 5 = cl ∧ ei 6 = br ∧ ei 7 = cr ∧
          ei 8 = bk ∧ ei 9 = ck ∧ ei 10 = i ∧
          ei 12 = (numRunMarked4 M qMark symMark i).1.s ∧
          ei 13 = (numRunMarked4 M qMark symMark i).1.l ∧
          ei 14 = (numRunMarked4 M qMark symMark i).1.r ∧
          ei 15 = (numRunMarked4 M qMark symMark i).2 ∧
          ei 16 = (numRunMarked4 M qMark symMark (i + 1)).1.s ∧
          ei 17 = (numRunMarked4 M qMark symMark (i + 1)).1.l ∧
          ei 18 = (numRunMarked4 M qMark symMark (i + 1)).1.r ∧
          ei 19 = (numRunMarked4 M qMark symMark (i + 1)).2 := by
        simp [ei, e0, Env.update]
      rcases hei_vals with ⟨h2, h3, h4, h5, h6, h7, h8, h9, h10, h12, h13, h14, h15, h16, h17, h18, h19⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [conjList4_holds,
            betaForm_exact ei _ _ _ _ (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]),
            betaForm_exact ei _ _ _ _ (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]),
            betaForm_exact ei _ _ _ _ (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]),
            betaForm_exact ei _ _ _ _ (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])]
        simp only [Term.eval, h2, h3, h4, h5, h6, h7, h8, h9, h10, h12, h13, h14, h15]
        exact ⟨hbs i (by omega), hbl i (by omega), hbr i (by omega), hbk i (by omega)⟩
      · rw [conjList4_holds,
            betaForm_exact ei _ _ _ _ (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]),
            betaForm_exact ei _ _ _ _ (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]),
            betaForm_exact ei _ _ _ _ (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]),
            betaForm_exact ei _ _ _ _ (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])]
        simp only [Term.eval, h2, h3, h4, h5, h6, h7, h8, h9, h10, h16, h17, h18, h19]
        exact ⟨hbs (i + 1) (by omega), hbl (i + 1) (by omega), hbr (i + 1) (by omega), hbk (i + 1) (by omega)⟩
      · exact (stepForm3_exact M ei
          (numRunMarked4 M qMark symMark i).1 (numRunMarked4 M qMark symMark (i + 1)).1
          h12 h13 h14 h16 h17 h18).mpr rfl
      · exact (markedCountStepForm_exact qMark symMark ei
          (numRunMarked4 M qMark symMark i).1.s
          (numRunMarked4 M qMark symMark i).1.r
          (numRunMarked4 M qMark symMark i).2
          (numRunMarked4 M qMark symMark (i + 1)).2
          h12 h14 h15 h19).mpr rfl
    · obtain ⟨hsf, hlf, hrf, hkf⟩ := hbnd_row t (Nat.le_refl _)
      rw [bEx_holds _ 12 _ _ (hrowBnd_not 12 (by decide))]
      refine ⟨(numRunMarked4 M qMark symMark t).1.s, by rw [hrowBnd_e0]; exact hsf, ?_⟩
      have hb12 := hbnd_upd hrowBnd_e0 (x := 12) (v := (numRunMarked4 M qMark symMark t).1.s) (by decide)
      rw [bEx_holds _ 13 _ _ (hrowBnd_not 13 (by decide))]
      refine ⟨(numRunMarked4 M qMark symMark t).1.l, by rw [hb12]; exact hlf, ?_⟩
      have hb13 := hbnd_upd hb12 (x := 13) (v := (numRunMarked4 M qMark symMark t).1.l) (by decide)
      rw [bEx_holds _ 14 _ _ (hrowBnd_not 14 (by decide))]
      refine ⟨(numRunMarked4 M qMark symMark t).1.r, by rw [hb13]; exact hrf, ?_⟩
      have hb14 := hbnd_upd hb13 (x := 14) (v := (numRunMarked4 M qMark symMark t).1.r) (by decide)
      rw [bEx_holds _ 15 _ _ (hrowBnd_not 15 (by decide))]
      refine ⟨(numRunMarked4 M qMark symMark t).2, by rw [hb14]; exact hkf, ?_⟩
      let ef := (((e0.update 12 (numRunMarked4 M qMark symMark t).1.s).update 13 (numRunMarked4 M qMark symMark t).1.l).update 14 (numRunMarked4 M qMark symMark t).1.r).update 15 (numRunMarked4 M qMark symMark t).2
      change (Form.and _ _).holds ef
      rw [and_holds, conjList4_holds]
      have ht_ef : tTerm.eval ef = t := by
        dsimp [ef]
        rw [ht_upd _ 15 _ (by decide), ht_upd _ 14 _ (by decide),
            ht_upd _ 13 _ (by decide), ht_upd _ 12 _ (by decide), ht_e0]
      have hn_ef : nTerm.eval ef = n := by
        dsimp [ef]
        rw [hn_upd _ 15 _ (by decide), hn_upd _ 14 _ (by decide),
            hn_upd _ 13 _ (by decide), hn_upd _ 12 _ (by decide), hn_e0]
      have hef : ef 2 = bs ∧ ef 3 = cs ∧ ef 4 = bl ∧ ef 5 = cl ∧ ef 6 = br ∧ ef 7 = cr ∧
          ef 8 = bk ∧ ef 9 = ck ∧ ef 12 = (numRunMarked4 M qMark symMark t).1.s ∧
          ef 13 = (numRunMarked4 M qMark symMark t).1.l ∧
          ef 14 = (numRunMarked4 M qMark symMark t).1.r ∧
          ef 15 = (numRunMarked4 M qMark symMark t).2 := by
        simp [ef, e0, Env.update]
      rcases hef with ⟨hf2, hf3, hf4, hf5, hf6, hf7, hf8, hf9, hf12, hf13, hf14, hf15⟩
      refine ⟨?_, ?_⟩
      · rw [betaForm_exact ef _ _ _ _ (by simp [Term.vars]) (by simp [Term.vars]) ht_not11 (by simp [Term.vars]),
            betaForm_exact ef _ _ _ _ (by simp [Term.vars]) (by simp [Term.vars]) ht_not11 (by simp [Term.vars]),
            betaForm_exact ef _ _ _ _ (by simp [Term.vars]) (by simp [Term.vars]) ht_not11 (by simp [Term.vars]),
            betaForm_exact ef _ _ _ _ (by simp [Term.vars]) (by simp [Term.vars]) ht_not11 (by simp [Term.vars])]
        simp only [Term.eval, ht_ef, hf2, hf3, hf4, hf5, hf6, hf7, hf8, hf9, hf12, hf13, hf14, hf15]
        exact ⟨hbs t (Nat.le_refl _), hbl t (Nat.le_refl _),
               hbr t (Nat.le_refl _), hbk t (Nat.le_refl _)⟩
      · simp only [Form.holds, Term.eval, hn_ef, hf15]
        rwa [(numRunMarked4_exact M qMark symMark t).2]

end MarkedPATrace

theorem markedBeepAtForm_exact (M : Spec.Machine) (qMark : Nat) (symMark : Bool) (t : Nat)
    (env : Spec.PA.Env) (ht : env 1 = t) :
    (markedBeepAtForm M qMark symMark (.var 1)).holds env ↔
      MarkedBeepAt M qMark symMark t := by
  have h := MarkedPATrace.markedBeepAtForm_term_exact M qMark symMark (.var 1)
    (by simp [Spec.PA.Term.vars]) env
  simpa [Spec.PA.Term.eval, ht] using h

theorem markedBeepAtNumeralForm_exact (M : Spec.Machine) (qMark : Nat) (symMark : Bool) (t : Nat) :
    Spec.PA.SentenceTrue (markedBeepAtNumeralForm M qMark symMark t) ↔
      MarkedBeepAt M qMark symMark t := by
  unfold Spec.PA.SentenceTrue markedBeepAtNumeralForm
  have h (env : Spec.PA.Env) :
      (markedBeepAtForm M qMark symMark (.num t)).holds env ↔
        MarkedBeepAt M qMark symMark t := by
    simpa [PATrace.eval_num] using
      MarkedPATrace.markedBeepAtForm_term_exact M qMark symMark (.num t)
        (by simp [PATrace.vars_num]) env
  exact ⟨fun hall => (h (fun _ => 0)).mp (hall (fun _ => 0)),
         fun hb env => (h env).mpr hb⟩

theorem markedBeepsInfinitelyOftenForm_exact
    (M : Spec.Machine) (qMark : Nat) (symMark : Bool) :
    Spec.PA.SentenceTrue (markedBeepsInfinitelyOftenForm M qMark symMark) ↔
      MarkedBeepsInfinitelyOften M qMark symMark := by
  unfold Spec.PA.SentenceTrue markedBeepsInfinitelyOftenForm MarkedBeepsInfinitelyOften
  constructor
  · intro hall N
    have hN := hall (fun _ => 0) N
    rw [PATrace.ex_holds] at hN
    obtain ⟨t, ht⟩ := hN
    rw [PATrace.and_holds, PATrace.le_holds] at ht
    obtain ⟨hle, hbeep⟩ := ht
    have hle' : N ≤ t := by simpa [Spec.PA.Term.eval, Spec.PA.Env.update] using hle
    exact ⟨t, hle', (markedBeepAtForm_exact M qMark symMark t _ rfl).mp hbeep⟩
  · intro hinf env N
    obtain ⟨t, hle, hbeep⟩ := hinf N
    rw [PATrace.ex_holds]
    refine ⟨t, (PATrace.and_holds _ _ _).mpr ⟨?_, ?_⟩⟩
    · rw [PATrace.le_holds]
      simpa [Spec.PA.Term.eval, Spec.PA.Env.update] using hle
    · exact (markedBeepAtForm_exact M qMark symMark t _ rfl).mpr hbeep

theorem markedNotEventuallySilentForm_exact
    (M : Spec.Machine) (qMark : Nat) (symMark : Bool) :
    Spec.PA.SentenceTrue (markedNotEventuallySilentForm M qMark symMark) ↔
      MarkedBeepsInfinitelyOften M qMark symMark := by
  constructor
  · intro hnes
    rw [← markedBeepsInfinitelyOftenForm_exact]
    intro env
    exact pa_sound (markedNotEventuallySilent_imp_infinitelyOften M qMark symMark) env (hnes env)
  · intro hinf env
    have hio := (markedBeepsInfinitelyOftenForm_exact M qMark symMark).mpr hinf env
    exact pa_sound (markedInfinitelyOften_imp_notEventuallySilent M qMark symMark) env hio

theorem notEventuallySilentForm_exact (M : Spec.Machine) (qBeep : Nat) :
    Spec.PA.SentenceTrue (notEventuallySilentForm M qBeep) ↔
      Spec.BeepsInfinitelyOften M qBeep := by
  constructor
  · intro hnes
    rw [← beepsInfinitelyOftenForm_exact]
    intro env
    exact pa_sound (notEventuallySilent_imp_infinitelyOften M qBeep) env (hnes env)
  · intro hinf env
    have hio := (beepsInfinitelyOftenForm_exact M qBeep).mpr hinf env
    exact pa_sound (infinitelyOften_imp_notEventuallySilent M qBeep) env hio

theorem markedSeenByForm_exact (M : Spec.Machine) (qMark : Nat) (symMark : Bool)
    (n t : Nat) (env : Spec.PA.Env) (hn : env 0 = n) (ht : env 1 = t) :
    (markedSeenByForm M qMark symMark (.var 0) (.var 1)).holds env ↔
      n < markedBeepCount M qMark symMark t := by
  have h := MarkedPATrace.markedSeenByForm_term_exact M qMark symMark (.var 0) (.var 1)
    (by simp [Spec.PA.Term.vars]) (by simp [Spec.PA.Term.vars]) env
  simpa [Spec.PA.Term.eval, hn, ht] using h

theorem markedBeepsInfinitelyManyTimesForm_exact
    (M : Spec.Machine) (qMark : Nat) (symMark : Bool) :
    Spec.PA.SentenceTrue (markedBeepsInfinitelyManyTimesForm M qMark symMark) ↔
      MarkedBeepsInfinitelyManyTimes M qMark symMark := by
  unfold Spec.PA.SentenceTrue markedBeepsInfinitelyManyTimesForm MarkedBeepsInfinitelyManyTimes
  constructor
  · intro hall n
    have hn := hall (fun _ => 0) n
    rw [PATrace.ex_holds] at hn
    obtain ⟨t, ht⟩ := hn
    exact ⟨t, (markedSeenByForm_exact M qMark symMark n t _ (by simp [Spec.PA.Env.update]) rfl).mp ht⟩
  · intro hmany env n
    obtain ⟨t, ht⟩ := hmany n
    rw [PATrace.ex_holds]
    exact ⟨t, (markedSeenByForm_exact M qMark symMark n t _ (by simp [Spec.PA.Env.update]) rfl).mpr ht⟩

/-! ## 4. Positive Controls & `Sigma1Form` / Free-Variable Structure -/

namespace MarkedPAControls
open Spec Spec.PA Spec.TraceEncoding PATrace PAControls

def posReadSymForm (symMark : Bool) (rTerm : Term) : PosForm :=
  if symMark then
    .bEx 24 (.succ rTerm) (.eq rTerm (.add (.mul (.num 2) (.var 24)) (.num 1)))
  else
    .bEx 24 (.succ rTerm) (.eq rTerm (.mul (.num 2) (.var 24)))

theorem posReadSymForm_toForm (symMark : Bool) (rTerm : Term) :
    (posReadSymForm symMark rTerm).toForm = readSymForm symMark rTerm := by
  cases symMark <;> rfl

theorem posReadSymForm_wellScoped (symMark : Bool) (rTerm : Term) (ht24 : 24 ∉ rTerm.vars) :
    (posReadSymForm symMark rTerm).WellScoped := by
  cases symMark <;> exact ⟨ht24, trivial⟩

def posMarkedBeepAtForm (M : Machine) (qMark : Nat) (symMark : Bool) (tTerm : Term) : PosForm :=
  let bs := Term.var 2; let cs := Term.var 3
  let bl := Term.var 4; let cl := Term.var 5
  let br := Term.var 6; let cr := Term.var 7
  let rowBnd := Term.add (.num (M.table.length + 2))
    (.add (.num 1) (.mul (.succ tTerm) (.add (.num 1) (.add cs (.add cl cr)))))
  let init3 := posConjList
    [ posBetaForm bs cs .zero (.num (M.entry + 1))
    , posBetaForm bl cl .zero .zero
    , posBetaForm br cr .zero .zero ]
  let decode3 (idx : Term) (base : Nat) : PosForm :=
    posConjList
      [ posBetaForm bs cs idx (.var base)
      , posBetaForm bl cl idx (.var (base + 1))
      , posBetaForm br cr idx (.var (base + 2)) ]
  let steps3 :=
    PosForm.bAll 10 tTerm <|
      .bEx 12 rowBnd <| .bEx 13 rowBnd <| .bEx 14 rowBnd <|
      .bEx 16 rowBnd <| .bEx 17 rowBnd <| .bEx 18 rowBnd <|
        posConjList [decode3 (.var 10) 12, decode3 (.succ (.var 10)) 16, posStepForm3 M]
  let final3 :=
    PosForm.bEx 12 rowBnd <| .bEx 13 rowBnd <| .bEx 14 rowBnd <|
      posConjList
        [ decode3 tTerm 12
        , .eq (.var 12) (.num (qMark + 1))
        , posReadSymForm symMark (.var 14) ]
  .ex 2 <| .ex 3 <| .ex 4 <| .ex 5 <| .ex 6 <| .ex 7 <|
    posConjList [init3, steps3, final3]

theorem posMarkedBeepAtForm_toForm (M : Machine) (qMark : Nat) (symMark : Bool) (tTerm : Term) :
    (posMarkedBeepAtForm M qMark symMark tTerm).toForm =
      markedBeepAtForm M qMark symMark tTerm := by
  unfold posMarkedBeepAtForm markedBeepAtForm posBetaForm betaForm
  simp only [PosForm.toForm, posConjList_toForm, List.map,
             posStepForm3_toForm, posReadSymForm_toForm]

theorem posMarkedBeepAtForm_wellScoped (M : Machine) (qMark : Nat) (symMark : Bool) (tTerm : Term)
    (ht : tTerm.vars = []) : (posMarkedBeepAtForm M qMark symMark tTerm).WellScoped := by
  have hrowBnd_not (k : Nat) (hk : 12 ≤ k) :
      k ∉ (Term.add (.num (M.table.length + 2))
        (.add (.num 1) (.mul (.succ tTerm)
          (.add (.num 1) (.add (.var 3) (.add (.var 5) (.var 7))))))).vars := by
    simp only [Term.vars, vars_num, ht, List.nil_append,
               List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    rintro (rfl | rfl | rfl) <;> omega
  have hbeta_ws (b c idx val : Term) (hb : 11 ∉ b.vars) : (posBetaForm b c idx val).WellScoped :=
    ⟨trivial, hb, trivial⟩
  unfold posMarkedBeepAtForm PosForm.WellScoped
  apply posConjList_wellScoped
  intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · apply posConjList_wellScoped
    intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> exact hbeta_ws _ _ _ _ (by simp [Term.vars])
  · refine ⟨by simp [ht],
            hrowBnd_not 12 (by decide), hrowBnd_not 13 (by decide), hrowBnd_not 14 (by decide),
            hrowBnd_not 16 (by decide), hrowBnd_not 17 (by decide), hrowBnd_not 18 (by decide), ?_⟩
    apply posConjList_wellScoped
    intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · apply posConjList_wellScoped
      intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> exact hbeta_ws _ _ _ _ (by simp [Term.vars])
    · apply posConjList_wellScoped
      intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> exact hbeta_ws _ _ _ _ (by simp [Term.vars])
    · exact posStepForm3_wellScoped M
  · refine ⟨hrowBnd_not 12 (by decide), hrowBnd_not 13 (by decide), hrowBnd_not 14 (by decide), ?_⟩
    apply posConjList_wellScoped
    intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · apply posConjList_wellScoped
      intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> exact hbeta_ws _ _ _ _ (by simp [Term.vars])
    · trivial
    · exact posReadSymForm_wellScoped symMark (.var 14) (by simp [Term.vars])

theorem freeVars_readSymForm_subset {symMark : Bool} {rTerm : Term} {v : Nat}
    (hv : v ∈ (readSymForm symMark rTerm).freeVars) : v ∈ rTerm.vars := by
  cases symMark
  · obtain ⟨hne24, hsrc⟩ := freeVars_bEx_subset hv
    rcases hsrc with hr | heq
    · exact hr
    · simp only [Form.freeVars, Term.vars, vars_num, List.nil_append, List.mem_append,
                 List.mem_cons, List.not_mem_nil, or_false] at heq
      rcases heq with hr | rfl
      · exact hr
      · exact False.elim (hne24 rfl)
  · obtain ⟨hne24, hsrc⟩ := freeVars_bEx_subset hv
    rcases hsrc with hr | heq
    · exact hr
    · simp only [Form.freeVars, Term.vars, vars_num, List.nil_append, List.append_nil,
                 List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at heq
      rcases heq with hr | rfl
      · exact hr
      · exact False.elim (hne24 rfl)

theorem freeVars_markedBeepAtForm_subset {M : Machine} {qMark : Nat} {symMark : Bool}
    {tTerm : Term} {v : Nat} (hv : v ∈ (markedBeepAtForm M qMark symMark tTerm).freeVars) :
    v ∈ tTerm.vars := by
  unfold markedBeepAtForm at hv
  simp only [Form.ex, Form.freeVars, List.mem_filter, bne_iff_ne] at hv
  rcases hv with ⟨⟨⟨⟨⟨⟨hv, hne2⟩, hne3⟩, hne4⟩, hne5⟩, hne6⟩, hne7⟩
  have not27 : v ∉ ([2, 3, 4, 5, 6, 7] : List Nat) := by
    simp [hne2, hne3, hne4, hne5, hne6, hne7]
  have rowBnd_sub {w : Nat} (hnot : w ∉ ([2, 3, 4, 5, 6, 7] : List Nat))
      (hw : w ∈ (Term.add (.num (M.table.length + 2))
        (.add (.num 1) (.mul (.succ tTerm)
          (.add (.num 1) (.add (.var 3) (.add (.var 5) (.var 7))))))).vars) :
      w ∈ tTerm.vars := by
    simp only [Term.vars, vars_num, List.nil_append,
               List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with ht | rfl | rfl | rfl
    · exact ht
    · exact False.elim (hnot (by simp))
    · exact False.elim (hnot (by simp))
    · exact False.elim (hnot (by simp))
  obtain ⟨part, hpmem, hvp⟩ := freeVars_conjList_subset hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpmem
  rcases hpmem with rfl | rfl | rfl
  · obtain ⟨b, hbmem, hvb⟩ := freeVars_conjList_subset hvp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hbmem
    rcases hbmem with rfl | rfl | rfl <;>
    · have hsub := freeVars_betaForm_subset hvb
      simp only [Term.vars, vars_num, List.mem_cons, List.not_mem_nil, or_false] at hsub
      rcases hsub with rfl | rfl <;> exact False.elim (not27 (by simp))
  · obtain ⟨hne10, hs10⟩ := freeVars_bAll_subset hvp
    rcases hs10 with ht | hs12
    · exact ht
    · obtain ⟨hne12, hs12⟩ := freeVars_bEx_subset hs12
      rcases hs12 with hb | hs13; · exact rowBnd_sub not27 hb
      obtain ⟨hne13, hs13⟩ := freeVars_bEx_subset hs13
      rcases hs13 with hb | hs14; · exact rowBnd_sub not27 hb
      obtain ⟨hne14, hs14⟩ := freeVars_bEx_subset hs14
      rcases hs14 with hb | hs16; · exact rowBnd_sub not27 hb
      obtain ⟨hne16, hs16⟩ := freeVars_bEx_subset hs16
      rcases hs16 with hb | hs17; · exact rowBnd_sub not27 hb
      obtain ⟨hne17, hs17⟩ := freeVars_bEx_subset hs17
      rcases hs17 with hb | hs18; · exact rowBnd_sub not27 hb
      obtain ⟨hne18, hs18⟩ := freeVars_bEx_subset hs18
      rcases hs18 with hb | hconj; · exact rowBnd_sub not27 hb
      obtain ⟨subf, hsmem, hvs⟩ := freeVars_conjList_subset hconj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hsmem
      rcases hsmem with rfl | rfl | rfl
      · obtain ⟨d, hdmem, hvd⟩ := freeVars_conjList_subset hvs
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hdmem
        rcases hdmem with rfl | rfl | rfl <;>
        · have hsub := freeVars_betaForm_subset hvd
          simp only [Term.vars, List.mem_cons, List.not_mem_nil, or_false] at hsub
          rcases hsub with rfl | rfl | rfl | rfl
          · exact False.elim (not27 (by simp))
          · exact False.elim (not27 (by simp))
          · exact False.elim (hne10 rfl)
          · omega
      · obtain ⟨d, hdmem, hvd⟩ := freeVars_conjList_subset hvs
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hdmem
        rcases hdmem with rfl | rfl | rfl <;>
        · have hsub := freeVars_betaForm_subset hvd
          simp only [Term.vars, List.mem_cons, List.not_mem_nil, or_false] at hsub
          rcases hsub with rfl | rfl | rfl | rfl
          · exact False.elim (not27 (by simp))
          · exact False.elim (not27 (by simp))
          · exact False.elim (hne10 rfl)
          · omega
      · have hin := freeVars_stepForm3_subset hvs
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hin
        rcases hin with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · obtain ⟨hne12, hs12⟩ := freeVars_bEx_subset hvp
    rcases hs12 with hb | hs13; · exact rowBnd_sub not27 hb
    obtain ⟨hne13, hs13⟩ := freeVars_bEx_subset hs13
    rcases hs13 with hb | hs14; · exact rowBnd_sub not27 hb
    obtain ⟨hne14, hs14⟩ := freeVars_bEx_subset hs14
    rcases hs14 with hb | hconj; · exact rowBnd_sub not27 hb
    obtain ⟨subf, hsmem, hvs⟩ := freeVars_conjList_subset hconj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hsmem
    rcases hsmem with rfl | rfl | rfl
    · obtain ⟨d, hdmem, hvd⟩ := freeVars_conjList_subset hvs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hdmem
      rcases hdmem with rfl | rfl | rfl <;>
      · have hsub := freeVars_betaForm_subset hvd
        simp only [Term.vars, List.mem_cons, List.not_mem_nil, or_false] at hsub
        rcases hsub with rfl | rfl | ht | rfl
        · exact False.elim (not27 (by simp))
        · exact False.elim (not27 (by simp))
        · exact ht
        · omega
    · simp only [Form.freeVars, Term.vars, vars_num, List.append_nil,
                 List.mem_cons, List.not_mem_nil, or_false] at hvs
      exact False.elim (hne12 hvs)
    · have h14 := freeVars_readSymForm_subset hvs
      simp only [Term.vars, List.mem_cons, List.not_mem_nil, or_false] at h14
      exact False.elim (hne14 h14)

theorem markedBeepAtNumeralForm_closed (M : Machine) (qMark : Nat) (symMark : Bool) (t : Nat) :
    (markedBeepAtNumeralForm M qMark symMark t).freeVars = [] := by
  cases hfv : (markedBeepAtNumeralForm M qMark symMark t).freeVars with
  | nil => rfl
  | cons v vs =>
    have hv : v ∈ (markedBeepAtForm M qMark symMark (.num t)).freeVars := by
      change v ∈ (markedBeepAtNumeralForm M qMark symMark t).freeVars
      rw [hfv]; exact .head _
    have hmem := freeVars_markedBeepAtForm_subset hv
    rw [vars_num] at hmem
    cases hmem

theorem freeVars_markedCountStepForm_subset {qMark : Nat} {symMark : Bool} {v : Nat}
    (hv : v ∈ (markedCountStepForm qMark symMark).freeVars) :
    v ∈ ([12, 14, 15, 19] : List Nat) := by
  unfold markedCountStepForm at hv
  obtain ⟨f, hmem, hvf⟩ := freeVars_disjList_subset hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl
  · simp only [Form.and, Form.freeVars, List.mem_append] at hvf
    rcases hvf with (hs | hr) | hk
    · simp [Term.vars, vars_num] at hs; simp [hs]
    · have h14 := freeVars_readSymForm_subset hr
      simp [Term.vars] at h14; simp [h14]
    · simp [Term.vars] at hk; rcases hk with rfl | rfl <;> simp
  · simp only [Form.and, Form.freeVars, List.mem_append] at hvf
    rcases hvf with hs | hk
    · simp [Term.vars, vars_num] at hs; simp [hs]
    · simp [Term.vars] at hk; rcases hk with rfl | rfl <;> simp
  · simp only [Form.and, Form.freeVars, List.mem_append] at hvf
    rcases hvf with hs | hk
    · simp [Term.vars, vars_num] at hs; simp [hs]
    · simp [Term.vars] at hk; rcases hk with rfl | rfl <;> simp
  · simp only [Form.and, Form.freeVars, List.mem_append] at hvf
    rcases hvf with hr | hk
    · have h14 := freeVars_readSymForm_subset hr
      simp [Term.vars] at h14; simp [h14]
    · simp [Term.vars] at hk; rcases hk with rfl | rfl <;> simp

theorem freeVars_markedSeenByForm_var01 (M : Machine) (qMark : Nat) (symMark : Bool) :
    ∀ v ∈ (markedSeenByForm M qMark symMark (.var 0) (.var 1)).freeVars, v = 0 ∨ v = 1 := by
  intro v hv
  unfold markedSeenByForm at hv
  simp only [Form.ex, Form.freeVars, List.mem_filter, bne_iff_ne] at hv
  rcases hv with ⟨⟨⟨⟨⟨⟨⟨⟨hv, hne2⟩, hne3⟩, hne4⟩, hne5⟩, hne6⟩, hne7⟩, hne8⟩, hne9⟩
  have not29 : v ∉ ([2, 3, 4, 5, 6, 7, 8, 9] : List Nat) := by
    simp [hne2, hne3, hne4, hne5, hne6, hne7, hne8, hne9]
  have rowBnd_sub {w : Nat} (hnot : w ∉ ([2, 3, 4, 5, 6, 7, 8, 9] : List Nat))
      (hw : w ∈ (Term.add (.num (M.table.length + 2))
        (.add (.num 1) (.mul (.succ (.var 1))
          (.add (.num 1) (.add (.var 3) (.add (.var 5) (.add (.var 7) (.var 9)))))))).vars) :
      w = 0 ∨ w = 1 := by
    simp only [Term.vars, vars_num, List.nil_append,
               List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact .inr rfl
    · exact False.elim (hnot (by simp))
    · exact False.elim (hnot (by simp))
    · exact False.elim (hnot (by simp))
    · exact False.elim (hnot (by simp))
  obtain ⟨part, hpmem, hvp⟩ := freeVars_conjList_subset hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpmem
  rcases hpmem with rfl | rfl | rfl
  · obtain ⟨b, hbmem, hvb⟩ := freeVars_conjList_subset hvp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hbmem
    rcases hbmem with rfl | rfl | rfl | rfl <;>
    · have hsub := freeVars_betaForm_subset hvb
      simp only [Term.vars, vars_num, List.mem_cons, List.not_mem_nil, or_false] at hsub
      rcases hsub with rfl | rfl <;> exact False.elim (not29 (by simp))
  · obtain ⟨hne10, hs10⟩ := freeVars_bAll_subset hvp
    rcases hs10 with ht | hs12
    · simp [Term.vars] at ht; exact .inr ht
    · obtain ⟨hne12, hs12⟩ := freeVars_bEx_subset hs12
      rcases hs12 with hb | hs13; · exact rowBnd_sub not29 hb
      obtain ⟨hne13, hs13⟩ := freeVars_bEx_subset hs13
      rcases hs13 with hb | hs14; · exact rowBnd_sub not29 hb
      obtain ⟨hne14, hs14⟩ := freeVars_bEx_subset hs14
      rcases hs14 with hb | hs15; · exact rowBnd_sub not29 hb
      obtain ⟨hne15, hs15⟩ := freeVars_bEx_subset hs15
      rcases hs15 with hb | hs16; · exact rowBnd_sub not29 hb
      obtain ⟨hne16, hs16⟩ := freeVars_bEx_subset hs16
      rcases hs16 with hb | hs17; · exact rowBnd_sub not29 hb
      obtain ⟨hne17, hs17⟩ := freeVars_bEx_subset hs17
      rcases hs17 with hb | hs18; · exact rowBnd_sub not29 hb
      obtain ⟨hne18, hs18⟩ := freeVars_bEx_subset hs18
      rcases hs18 with hb | hs19; · exact rowBnd_sub not29 hb
      obtain ⟨hne19, hs19⟩ := freeVars_bEx_subset hs19
      rcases hs19 with hb | hconj; · exact rowBnd_sub not29 hb
      obtain ⟨subf, hsmem, hvs⟩ := freeVars_conjList_subset hconj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hsmem
      rcases hsmem with rfl | rfl | rfl | rfl
      · obtain ⟨d, hdmem, hvd⟩ := freeVars_conjList_subset hvs
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hdmem
        rcases hdmem with rfl | rfl | rfl | rfl <;>
        · have hsub := freeVars_betaForm_subset hvd
          simp only [Term.vars, List.mem_cons, List.not_mem_nil, or_false] at hsub
          rcases hsub with rfl | rfl | rfl | rfl
          · exact False.elim (not29 (by simp))
          · exact False.elim (not29 (by simp))
          · exact False.elim (hne10 rfl)
          · omega
      · obtain ⟨d, hdmem, hvd⟩ := freeVars_conjList_subset hvs
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hdmem
        rcases hdmem with rfl | rfl | rfl | rfl <;>
        · have hsub := freeVars_betaForm_subset hvd
          simp only [Term.vars, List.mem_cons, List.not_mem_nil, or_false] at hsub
          rcases hsub with rfl | rfl | rfl | rfl
          · exact False.elim (not29 (by simp))
          · exact False.elim (not29 (by simp))
          · exact False.elim (hne10 rfl)
          · omega
      · have hin := freeVars_stepForm3_subset hvs
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hin
        rcases hin with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      · have hin := freeVars_markedCountStepForm_subset hvs
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hin
        rcases hin with rfl | rfl | rfl | rfl <;> omega
  · obtain ⟨hne12, hs12⟩ := freeVars_bEx_subset hvp
    rcases hs12 with hb | hs13; · exact rowBnd_sub not29 hb
    obtain ⟨hne13, hs13⟩ := freeVars_bEx_subset hs13
    rcases hs13 with hb | hs14; · exact rowBnd_sub not29 hb
    obtain ⟨hne14, hs14⟩ := freeVars_bEx_subset hs14
    rcases hs14 with hb | hs15; · exact rowBnd_sub not29 hb
    obtain ⟨hne15, hs15⟩ := freeVars_bEx_subset hs15
    rcases hs15 with hb | hand; · exact rowBnd_sub not29 hb
    simp only [Form.and, Form.freeVars, List.mem_append] at hand
    rcases hand with hdec | hnlt
    · obtain ⟨d, hdmem, hvd⟩ := freeVars_conjList_subset hdec
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hdmem
      rcases hdmem with rfl | rfl | rfl | rfl <;>
      · have hsub := freeVars_betaForm_subset hvd
        simp only [Term.vars, List.mem_cons, List.not_mem_nil, or_false] at hsub
        rcases hsub with rfl | rfl | rfl | rfl
        · exact False.elim (not29 (by simp))
        · exact False.elim (not29 (by simp))
        · exact .inr rfl
        · omega
    · simp only [Term.vars, List.mem_cons, List.not_mem_nil, or_false] at hnlt
      rcases hnlt with rfl | rfl
      · exact .inl rfl
      · exact False.elim (hne15 rfl)

theorem sigma1_readSymForm (symMark : Bool) (rTerm : Term) :
    Sigma1Form (readSymForm symMark rTerm) := by
  cases symMark <;> exact CutElim.Sigma1Form.bEx 24 _ (.eq _ _)

theorem sigma1_markedCountStepForm (qMark : Nat) (symMark : Bool) :
    Sigma1Form (markedCountStepForm qMark symMark) := by
  unfold markedCountStepForm
  apply CutElim.Sigma1Form.disjList
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact .and (.and (.eq _ _) (sigma1_readSymForm symMark _)) (.eq _ _)
  · exact .and (.lt _ _) (.eq _ _)
  · exact .and (.lt _ _) (.eq _ _)
  · exact .and (sigma1_readSymForm (!symMark) _) (.eq _ _)

theorem sigma1_markedBeepAtForm (M : Machine) (qMark : Nat) (symMark : Bool) (tTerm : Term)
    (ht : 10 ∉ tTerm.vars) : Sigma1Form (markedBeepAtForm M qMark symMark tTerm) := by
  unfold markedBeepAtForm
  refine .ex 2 (.ex 3 (.ex 4 (.ex 5 (.ex 6 (.ex 7 ?_)))))
  apply CutElim.Sigma1Form.conjList
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl
  · apply CutElim.Sigma1Form.conjList
    intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl <;> exact CutElim.sigma1_betaForm _ _ _ _
  · refine .bAll 10 _ ht ?_
    refine CutElim.Sigma1Form.bEx 12 _ <| CutElim.Sigma1Form.bEx 13 _ <|
      CutElim.Sigma1Form.bEx 14 _ <| CutElim.Sigma1Form.bEx 16 _ <|
      CutElim.Sigma1Form.bEx 17 _ <| CutElim.Sigma1Form.bEx 18 _ ?_
    apply CutElim.Sigma1Form.conjList
    intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl
    · apply CutElim.Sigma1Form.conjList
      intro h hh; simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl | rfl <;> exact CutElim.sigma1_betaForm _ _ _ _
    · apply CutElim.Sigma1Form.conjList
      intro h hh; simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl | rfl <;> exact CutElim.sigma1_betaForm _ _ _ _
    · exact CutElim.sigma1_stepForm3 M
  · refine CutElim.Sigma1Form.bEx 12 _ <| CutElim.Sigma1Form.bEx 13 _ <|
      CutElim.Sigma1Form.bEx 14 _ ?_
    apply CutElim.Sigma1Form.conjList
    intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl
    · apply CutElim.Sigma1Form.conjList
      intro h hh; simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl | rfl <;> exact CutElim.sigma1_betaForm _ _ _ _
    · exact .eq _ _
    · exact sigma1_readSymForm symMark _

theorem sigma1_markedSeenByForm (M : Machine) (qMark : Nat) (symMark : Bool)
    (nTerm tTerm : Term) (ht : 10 ∉ tTerm.vars) :
    Sigma1Form (markedSeenByForm M qMark symMark nTerm tTerm) := by
  unfold markedSeenByForm
  refine .ex 2 (.ex 3 (.ex 4 (.ex 5 (.ex 6 (.ex 7 (.ex 8 (.ex 9 ?_)))))))
  apply CutElim.Sigma1Form.conjList
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl
  · apply CutElim.Sigma1Form.conjList
    intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> exact CutElim.sigma1_betaForm _ _ _ _
  · refine .bAll 10 _ ht ?_
    refine CutElim.Sigma1Form.bEx 12 _ <| CutElim.Sigma1Form.bEx 13 _ <|
      CutElim.Sigma1Form.bEx 14 _ <| CutElim.Sigma1Form.bEx 15 _ <|
      CutElim.Sigma1Form.bEx 16 _ <| CutElim.Sigma1Form.bEx 17 _ <|
      CutElim.Sigma1Form.bEx 18 _ <| CutElim.Sigma1Form.bEx 19 _ ?_
    apply CutElim.Sigma1Form.conjList
    intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · apply CutElim.Sigma1Form.conjList
      intro h hh; simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl | rfl | rfl <;> exact CutElim.sigma1_betaForm _ _ _ _
    · apply CutElim.Sigma1Form.conjList
      intro h hh; simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl | rfl | rfl <;> exact CutElim.sigma1_betaForm _ _ _ _
    · exact CutElim.sigma1_stepForm3 M
    · exact sigma1_markedCountStepForm qMark symMark
  · refine CutElim.Sigma1Form.bEx 12 _ <| CutElim.Sigma1Form.bEx 13 _ <|
      CutElim.Sigma1Form.bEx 14 _ <| CutElim.Sigma1Form.bEx 15 _
        (.and ?_ (.lt _ _))
    apply CutElim.Sigma1Form.conjList
    intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> exact CutElim.sigma1_betaForm _ _ _ _

theorem safeSubst_markedBeepAt_var0 (M : Machine) (qMark : Nat) (symMark : Bool) :
    SafeSubst 1 (.var 0) (markedBeepAtForm M qMark symMark (.var 1)) := by
  have noAll0_beta (b c idx val : Term) : noAll0 (betaForm b c idx val) :=
    ⟨trivial, noAll0_bEx (by decide) trivial⟩
  have noAll0_read (b : Bool) (rTerm : Term) : noAll0 (readSymForm b rTerm) := by
    cases b <;> exact noAll0_bEx (by decide) trivial
  have noAll0_arms (q : Nat) (T : Table) : ∀ f ∈ tableArms q T, noAll0 f := by
    induction T generalizing q with
    | nil => intro _ h; cases h
    | cons row rest ih =>
      obtain ⟨tr0, tr1⟩ := row
      intro f hf
      simp only [tableArms, List.mem_cons] at hf
      rcases hf with rfl | rfl | hm
      · unfold transArmForm; apply noAll0_conjList
        intro g hg; simp at hg; rcases hg with rfl | rfl | rfl | rfl
        · trivial
        · trivial
        · trivial
        · cases tr0.dir <;> exact ⟨trivial, trivial⟩
      · unfold transArmForm; apply noAll0_conjList
        intro g hg; simp at hg; rcases hg with rfl | rfl | rfl | rfl
        · trivial
        · trivial
        · trivial
        · cases tr1.dir <;> exact ⟨trivial, trivial⟩
      · exact ih (q + 1) f hm
  apply safeSubst_var0_of_noAll0
  unfold markedBeepAtForm
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  apply noAll0_conjList
  intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl
  · apply noAll0_conjList; intro g hg; simp at hg; rcases hg with rfl | rfl | rfl <;> exact noAll0_beta _ _ _ _
  · refine ⟨by decide, trivial,
            noAll0_bEx (by decide) <| noAll0_bEx (by decide) <| noAll0_bEx (by decide) <|
            noAll0_bEx (by decide) <| noAll0_bEx (by decide) <| noAll0_bEx (by decide) ?_⟩
    apply noAll0_conjList; intro g hg; simp at hg; rcases hg with rfl | rfl | rfl
    · apply noAll0_conjList; intro h hh; simp at hh; rcases hh with rfl | rfl | rfl <;> exact noAll0_beta _ _ _ _
    · apply noAll0_conjList; intro h hh; simp at hh; rcases hh with rfl | rfl | rfl <;> exact noAll0_beta _ _ _ _
    · unfold stepForm3
      refine noAll0_bEx (by decide) <| noAll0_bEx (by decide) <|
             noAll0_bEx (by decide) <| noAll0_bEx (by decide) ?_
      apply noAll0_conjList; intro h hh; simp at hh; rcases hh with rfl | rfl | rfl
      · trivial
      · trivial
      · apply noAll0_disjList; intro k hk; simp only [List.mem_cons] at hk
        rcases hk with rfl | rfl | hm
        · apply noAll0_conjList; intro z hz; simp at hz; rcases hz with rfl | rfl | rfl | rfl <;> trivial
        · apply noAll0_conjList; intro z hz; simp at hz; rcases hz with rfl | rfl | rfl | rfl <;> trivial
        · exact noAll0_arms 0 M.table k hm
  · refine noAll0_bEx (by decide) <| noAll0_bEx (by decide) <| noAll0_bEx (by decide) ?_
    apply noAll0_conjList; intro g hg; simp at hg; rcases hg with rfl | rfl | rfl
    · apply noAll0_conjList; intro h hh; simp at hh; rcases hh with rfl | rfl | rfl <;> exact noAll0_beta _ _ _ _
    · trivial
    · exact noAll0_read symMark _

theorem subst_readSymForm_low (symMark : Bool) {x : Nat} (hx : x < 12) (s : Term) :
    (readSymForm symMark (.var 14)).subst x s = readSymForm symMark (.var 14) := by
  have h14 : (14 : Nat) ≠ x := by omega
  have h24 : (24 : Nat) ≠ x := by omega
  cases symMark <;>
    simp [readSymForm, readZeroForm, readOneForm, Form.bEx, Form.ex, Form.and,
          Form.subst, Term.subst, h14, h24]

theorem markedBeepAtForm_subst_var0 (M : Machine) (qMark : Nat) (symMark : Bool) :
    (markedBeepAtForm M qMark symMark (.var 1)).subst 1 (.var 0) =
      markedBeepAtForm M qMark symMark (.var 0) := by
  unfold markedBeepAtForm betaForm
  simp [Form.ex, Form.bAll, Form.bEx, Form.and, Form.subst, Term.subst,
        subst_conjList, subst_stepForm3_low M (by decide : 1 < 12),
        subst_readSymForm_low symMark (by decide : 1 < 12)]

theorem derives_readZeroForm_zero : Derives (readZeroForm .zero) := by
  unfold readZeroForm
  apply derives_bEx_witness (w := .zero) rfl (by simp [Term.vars]) (zero_lt_succ .zero)
  simp only [Form.subst, Term.subst, term_subst_num, ite_true]
  exact eq_symm (Derives.pa5 (.num 2))

end MarkedPAControls

/-- Σ₁-completeness positive control for finite marked beeps:
    whenever `MarkedBeepAt M qMark symMark t` holds, `PA` derives `markedBeepAtNumeralForm`. -/
theorem pa_derives_finite_marked_beep
    (M : Spec.Machine) (qMark : Nat) (symMark : Bool) (t : Nat)
    (h : MarkedBeepAt M qMark symMark t) :
    Spec.PA.Derives (markedBeepAtNumeralForm M qMark symMark t) := by
  have htrue : (markedBeepAtNumeralForm M qMark symMark t).holds PAControls.env0 :=
    (markedBeepAtNumeralForm_exact M qMark symMark t).mpr h PAControls.env0
  have hcl : (markedBeepAtNumeralForm M qMark symMark t).freeVars = [] :=
    MarkedPAControls.markedBeepAtNumeralForm_closed M qMark symMark t
  have hpos := MarkedPAControls.posMarkedBeepAtForm_toForm M qMark symMark (.num t)
  change Spec.PA.Derives (markedBeepAtForm M qMark symMark (.num t))
  rw [← hpos]
  apply PAControls.PosForm.sigma1_complete
  · rw [hpos]; exact hcl
  · exact MarkedPAControls.posMarkedBeepAtForm_wellScoped M qMark symMark (.num t)
      (PATrace.vars_num t)
  · rw [hpos]; exact htrue

/-- Infinite-beeping positive control for marked transitions:
    `PA` derives `markedBeepsInfinitelyOftenForm Spec.trivialBeeper 0 false`. -/
theorem pa_derives_trivial_marked_beeper :
    Spec.PA.Derives (markedBeepsInfinitelyOftenForm Spec.trivialBeeper 0 false) := by
  open Spec Spec.PA Spec.TraceEncoding PATrace PAControls MarkedPAControls in
  apply Derives.gen 0
  have hs1 : SafeSubst 1 (.var 0)
      (.and (.le (.var 0) (.var 1)) (markedBeepAtForm trivialBeeper 0 false (.var 1))) :=
    ⟨trivial, safeSubst_markedBeepAt_var0 trivialBeeper 0 false⟩
  apply ex_intro hs1
  have hsub1 :
      (Form.and (.le (.var 0) (.var 1))
        (markedBeepAtForm trivialBeeper 0 false (.var 1))).subst 1 (.var 0) =
      Form.and (.le (.var 0) (.var 0))
        (markedBeepAtForm trivialBeeper 0 false (.var 0)) := by
    simp [Form.and, Form.le, Form.subst, Term.subst, markedBeepAtForm_subst_var0]
  rw [hsub1]
  apply and_intro (lt_succ_self (.var 0))
  unfold markedBeepAtForm
  apply ex_intro (safeSubst_of_vars_nil 2 (vars_num 1) _)
  simp only [subst_ex_ne (by decide : (3 : Nat) ≠ 2), subst_ex_ne (by decide : (4 : Nat) ≠ 2),
             subst_ex_ne (by decide : (5 : Nat) ≠ 2), subst_ex_ne (by decide : (6 : Nat) ≠ 2),
             subst_ex_ne (by decide : (7 : Nat) ≠ 2)]
  apply ex_intro (safeSubst_of_vars_nil 3 (vars_num 1) _)
  simp only [subst_ex_ne (by decide : (4 : Nat) ≠ 3), subst_ex_ne (by decide : (5 : Nat) ≠ 3),
             subst_ex_ne (by decide : (6 : Nat) ≠ 3), subst_ex_ne (by decide : (7 : Nat) ≠ 3)]
  apply ex_intro (safeSubst_of_vars_nil 4 (s := .zero) rfl _)
  simp only [subst_ex_ne (by decide : (5 : Nat) ≠ 4), subst_ex_ne (by decide : (6 : Nat) ≠ 4),
             subst_ex_ne (by decide : (7 : Nat) ≠ 4)]
  apply ex_intro (safeSubst_of_vars_nil 5 (s := .zero) rfl _)
  simp only [subst_ex_ne (by decide : (6 : Nat) ≠ 5), subst_ex_ne (by decide : (7 : Nat) ≠ 5)]
  apply ex_intro (safeSubst_of_vars_nil 6 (s := .zero) rfl _)
  simp only [subst_ex_ne (by decide : (7 : Nat) ≠ 6)]
  apply ex_intro (safeSubst_of_vars_nil 7 (s := .zero) rfl _)
  let tSucc := Term.succ (.var 0)
  let rowBnd0 := Term.add (.num 3)
    (.add (.num 1) (.mul tSucc (.add (.num 1) (.add (.num 1) (.add .zero .zero)))))
  have hrowBnd_not (k : Nat) (hk : 12 ≤ k) : k ∉ rowBnd0.vars := by
    simp [rowBnd0, tSucc, Term.vars, vars_num]
    omega
  let tailTerm := Term.add (.num 1) (.mul tSucc (.add (.num 1) (.add (.num 1) (.add .zero .zero))))
  have hrow_eq : Derives (.eq rowBnd0 (.succ (.succ (.succ (.add .zero tailTerm))))) := by
    change Derives (.eq (.add (.succ (.succ (.succ .zero))) tailTerm)
                        (.succ (.succ (.succ (.add .zero tailTerm)))))
    have s1 := succ_add (.succ (.succ .zero)) tailTerm
    have s2 := congr_succ (succ_add (.succ .zero) tailTerm)
    have s3 := congr_succ (congr_succ (succ_add .zero tailTerm))
    exact eq_trans s1 (eq_trans s2 s3)
  have h0_lt_bnd : Derives (.lt .zero rowBnd0) :=
    Derives.mp (lt_rw_right .zero (eq_symm hrow_eq))
               (zero_lt_succ (.succ (.succ (.add .zero tailTerm))))
  have h1_lt_bnd : Derives (.lt (.num 1) rowBnd0) :=
    Derives.mp (lt_rw_right (.num 1) (eq_symm hrow_eq))
               (one_lt_succ_succ (.succ (.add .zero tailTerm)))
  have hsub_rowBnd (k : Nat) (hk : 12 ≤ k) (w : Term) : rowBnd0.subst k w = rowBnd0 :=
    term_subst_of_not_mem rowBnd0 k w (hrowBnd_not k hk)
  let stepClosedForm := stepClosedTrivial
  have hstep_der : Derives stepClosedForm := derives_stepClosedTrivial
  have hbody_eq :
      (((((((conjList
        [ conjList
            [ betaForm (.var 2) (.var 3) .zero (.num 1)
            , betaForm (.var 4) (.var 5) .zero .zero
            , betaForm (.var 6) (.var 7) .zero .zero ]
        , Form.bAll 10 (.var 0) <|
            .bEx 12 (.add (.num 3)
              (.add (.num 1) (.mul tSucc (.add (.num 1) (.add (.var 3) (.add (.var 5) (.var 7))))))) <|
            .bEx 13 (.add (.num 3)
              (.add (.num 1) (.mul tSucc (.add (.num 1) (.add (.var 3) (.add (.var 5) (.var 7))))))) <|
            .bEx 14 (.add (.num 3)
              (.add (.num 1) (.mul tSucc (.add (.num 1) (.add (.var 3) (.add (.var 5) (.var 7))))))) <|
            .bEx 16 (.add (.num 3)
              (.add (.num 1) (.mul tSucc (.add (.num 1) (.add (.var 3) (.add (.var 5) (.var 7))))))) <|
            .bEx 17 (.add (.num 3)
              (.add (.num 1) (.mul tSucc (.add (.num 1) (.add (.var 3) (.add (.var 5) (.var 7))))))) <|
            .bEx 18 (.add (.num 3)
              (.add (.num 1) (.mul tSucc (.add (.num 1) (.add (.var 3) (.add (.var 5) (.var 7))))))) <|
              conjList
                [ conjList
                    [ betaForm (.var 2) (.var 3) (.var 10) (.var 12)
                    , betaForm (.var 4) (.var 5) (.var 10) (.var 13)
                    , betaForm (.var 6) (.var 7) (.var 10) (.var 14) ]
                , conjList
                    [ betaForm (.var 2) (.var 3) (.succ (.var 10)) (.var 16)
                    , betaForm (.var 4) (.var 5) (.succ (.var 10)) (.var 17)
                    , betaForm (.var 6) (.var 7) (.succ (.var 10)) (.var 18) ]
                , stepForm3 trivialBeeper ]
        , Form.bEx 12 (.add (.num 3)
            (.add (.num 1) (.mul tSucc (.add (.num 1) (.add (.var 3) (.add (.var 5) (.var 7))))))) <|
          .bEx 13 (.add (.num 3)
            (.add (.num 1) (.mul tSucc (.add (.num 1) (.add (.var 3) (.add (.var 5) (.var 7))))))) <|
          .bEx 14 (.add (.num 3)
            (.add (.num 1) (.mul tSucc (.add (.num 1) (.add (.var 3) (.add (.var 5) (.var 7))))))) <|
            conjList
              [ conjList
                  [ betaForm (.var 2) (.var 3) (.var 0) (.var 12)
                  , betaForm (.var 4) (.var 5) (.var 0) (.var 13)
                  , betaForm (.var 6) (.var 7) (.var 0) (.var 14) ]
              , .eq (.var 12) (.num 1)
              , readSymForm false (.var 14) ] ]).subst 2 (.num 1)).subst 3 (.num 1)).subst 4 .zero).subst 5 .zero).subst 6 .zero).subst 7 .zero)
      =
      conjList
        [ conjList
            [ betaForm (.num 1) (.num 1) .zero (.num 1)
            , betaForm .zero .zero .zero .zero
            , betaForm .zero .zero .zero .zero ]
        , Form.bAll 10 (.var 0) <|
            .bEx 12 rowBnd0 <| .bEx 13 rowBnd0 <| .bEx 14 rowBnd0 <|
            .bEx 16 rowBnd0 <| .bEx 17 rowBnd0 <| .bEx 18 rowBnd0 <|
              conjList
                [ conjList
                    [ betaForm (.num 1) (.num 1) (.var 10) (.var 12)
                    , betaForm .zero .zero (.var 10) (.var 13)
                    , betaForm .zero .zero (.var 10) (.var 14) ]
                , conjList
                    [ betaForm (.num 1) (.num 1) (.succ (.var 10)) (.var 16)
                    , betaForm .zero .zero (.succ (.var 10)) (.var 17)
                    , betaForm .zero .zero (.succ (.var 10)) (.var 18) ]
                , stepForm3 trivialBeeper ]
        , Form.bEx 12 rowBnd0 <| .bEx 13 rowBnd0 <| .bEx 14 rowBnd0 <|
            conjList
              [ conjList
                  [ betaForm (.num 1) (.num 1) (.var 0) (.var 12)
                  , betaForm .zero .zero (.var 0) (.var 13)
                  , betaForm .zero .zero (.var 0) (.var 14) ]
              , .eq (.var 12) (.num 1)
              , readSymForm false (.var 14) ] ] := by
    simp [rowBnd0, tSucc, betaForm, Form.bAll, Form.bEx, Form.ex, Form.and,
          Form.subst, Term.subst, subst_conjList,
          subst_stepForm3_low trivialBeeper (by decide : 2 < 12),
          subst_stepForm3_low trivialBeeper (by decide : 3 < 12),
          subst_stepForm3_low trivialBeeper (by decide : 4 < 12),
          subst_stepForm3_low trivialBeeper (by decide : 5 < 12),
          subst_stepForm3_low trivialBeeper (by decide : 6 < 12),
          subst_stepForm3_low trivialBeeper (by decide : 7 < 12),
          subst_readSymForm_low false (by decide : 2 < 12),
          subst_readSymForm_low false (by decide : 3 < 12),
          subst_readSymForm_low false (by decide : 4 < 12),
          subst_readSymForm_low false (by decide : 5 < 12),
          subst_readSymForm_low false (by decide : 6 < 12),
          subst_readSymForm_low false (by decide : 7 < 12)]
  refine Eq.mpr (congrArg Derives hbody_eq) ?_
  apply conjList_intro
  intro part hpart; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpart
  rcases hpart with rfl | rfl | rfl
  · apply conjList_intro
    intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact derives_betaForm_one_one .zero (by simp [Term.vars])
    · exact derives_betaForm_zero_zero .zero (by simp [Term.vars])
    · exact derives_betaForm_zero_zero .zero (by simp [Term.vars])
  · apply Derives.gen 10
    apply Derives.mp (Derives.k1 _ _)
    apply derives_bEx_witness (w := .num 1) (vars_num 1) (hrowBnd_not 12 (by decide)) h1_lt_bnd
    simp only [subst_bEx_ne (by decide : (13 : Nat) ≠ 12), subst_bEx_ne (by decide : (14 : Nat) ≠ 12),
               subst_bEx_ne (by decide : (16 : Nat) ≠ 12), subst_bEx_ne (by decide : (17 : Nat) ≠ 12),
               subst_bEx_ne (by decide : (18 : Nat) ≠ 12), hsub_rowBnd 12 (by decide)]
    apply derives_bEx_witness (w := .zero) rfl (hrowBnd_not 13 (by decide)) h0_lt_bnd
    simp only [subst_bEx_ne (by decide : (14 : Nat) ≠ 13), subst_bEx_ne (by decide : (16 : Nat) ≠ 13),
               subst_bEx_ne (by decide : (17 : Nat) ≠ 13), subst_bEx_ne (by decide : (18 : Nat) ≠ 13),
               hsub_rowBnd 13 (by decide)]
    apply derives_bEx_witness (w := .zero) rfl (hrowBnd_not 14 (by decide)) h0_lt_bnd
    simp only [subst_bEx_ne (by decide : (16 : Nat) ≠ 14), subst_bEx_ne (by decide : (17 : Nat) ≠ 14),
               subst_bEx_ne (by decide : (18 : Nat) ≠ 14), hsub_rowBnd 14 (by decide)]
    apply derives_bEx_witness (w := .num 1) (vars_num 1) (hrowBnd_not 16 (by decide)) h1_lt_bnd
    simp only [subst_bEx_ne (by decide : (17 : Nat) ≠ 16), subst_bEx_ne (by decide : (18 : Nat) ≠ 16),
               hsub_rowBnd 16 (by decide)]
    apply derives_bEx_witness (w := .zero) rfl (hrowBnd_not 17 (by decide)) h0_lt_bnd
    simp only [subst_bEx_ne (by decide : (18 : Nat) ≠ 17), hsub_rowBnd 17 (by decide)]
    apply derives_bEx_witness (w := .zero) rfl (hrowBnd_not 18 (by decide)) h0_lt_bnd
    have hinner_eq :
        (((((((conjList
          [ conjList
              [ betaForm (.num 1) (.num 1) (.var 10) (.var 12)
              , betaForm .zero .zero (.var 10) (.var 13)
              , betaForm .zero .zero (.var 10) (.var 14) ]
          , conjList
              [ betaForm (.num 1) (.num 1) (.succ (.var 10)) (.var 16)
              , betaForm .zero .zero (.succ (.var 10)) (.var 17)
              , betaForm .zero .zero (.succ (.var 10)) (.var 18) ]
          , stepForm3 trivialBeeper ]).subst 12 (.num 1)).subst 13 .zero).subst 14 .zero).subst 16 (.num 1)).subst 17 .zero).subst 18 .zero)
        =
        conjList
          [ conjList
              [ betaForm (.num 1) (.num 1) (.var 10) (.num 1)
              , betaForm .zero .zero (.var 10) .zero
              , betaForm .zero .zero (.var 10) .zero ]
          , conjList
              [ betaForm (.num 1) (.num 1) (.succ (.var 10)) (.num 1)
              , betaForm .zero .zero (.succ (.var 10)) .zero
              , betaForm .zero .zero (.succ (.var 10)) .zero ]
          , stepClosedForm ] := by
      simp [stepClosedForm, stepClosedTrivial, betaForm, Form.bEx, Form.ex, Form.and,
            Form.subst, Term.subst, subst_conjList]
    refine Eq.mpr (congrArg Derives hinner_eq) ?_
    apply conjList_intro
    intro sub hsub; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsub
    rcases hsub with rfl | rfl | rfl
    · apply conjList_intro
      intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl
      · exact derives_betaForm_one_one (.var 10) (by simp [Term.vars])
      · exact derives_betaForm_zero_zero (.var 10) (by simp [Term.vars])
      · exact derives_betaForm_zero_zero (.var 10) (by simp [Term.vars])
    · apply conjList_intro
      intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl
      · exact derives_betaForm_one_one (.succ (.var 10)) (by simp [Term.vars])
      · exact derives_betaForm_zero_zero (.succ (.var 10)) (by simp [Term.vars])
      · exact derives_betaForm_zero_zero (.succ (.var 10)) (by simp [Term.vars])
    · exact hstep_der
  · apply derives_bEx_witness (w := .num 1) (vars_num 1) (hrowBnd_not 12 (by decide)) h1_lt_bnd
    simp only [subst_bEx_ne (by decide : (13 : Nat) ≠ 12), subst_bEx_ne (by decide : (14 : Nat) ≠ 12),
               hsub_rowBnd 12 (by decide)]
    apply derives_bEx_witness (w := .zero) rfl (hrowBnd_not 13 (by decide)) h0_lt_bnd
    simp only [subst_bEx_ne (by decide : (14 : Nat) ≠ 13), hsub_rowBnd 13 (by decide)]
    apply derives_bEx_witness (w := .zero) rfl (hrowBnd_not 14 (by decide)) h0_lt_bnd
    have hfinal_eq :
        ((((conjList
          [ conjList
              [ betaForm (.num 1) (.num 1) (.var 0) (.var 12)
              , betaForm .zero .zero (.var 0) (.var 13)
              , betaForm .zero .zero (.var 0) (.var 14) ]
          , .eq (.var 12) (.num 1)
          , readSymForm false (.var 14) ]).subst 12 (.num 1)).subst 13 .zero).subst 14 .zero)
        =
        conjList
          [ conjList
              [ betaForm (.num 1) (.num 1) (.var 0) (.num 1)
              , betaForm .zero .zero (.var 0) .zero
              , betaForm .zero .zero (.var 0) .zero ]
          , .eq (.num 1) (.num 1)
          , readZeroForm .zero ] := by
      simp [readSymForm, readZeroForm, betaForm, Form.bEx, Form.ex, Form.and,
            Form.subst, Term.subst, subst_conjList]
    refine Eq.mpr (congrArg Derives hfinal_eq) ?_
    apply conjList_intro
    intro sub hsub; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsub
    rcases hsub with rfl | rfl | rfl
    · apply conjList_intro
      intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl
      · exact derives_betaForm_one_one (.var 0) (by simp [Term.vars])
      · exact derives_betaForm_zero_zero (.var 0) (by simp [Term.vars])
      · exact derives_betaForm_zero_zero (.var 0) (by simp [Term.vars])
    · exact Derives.eqRefl (.num 1)
    · exact derives_readZeroForm_zero

theorem pa_not_derives_neg_marked_infinitely_often
    (M : Spec.Machine) (qMark : Nat) (symMark : Bool)
    (h : MarkedBeepsInfinitelyOften M qMark symMark) :
    ¬ Spec.PA.Derives (.neg (markedBeepsInfinitelyOftenForm M qMark symMark)) := by
  intro hder
  have htrue := (markedBeepsInfinitelyOftenForm_exact M qMark symMark).mpr h PAControls.env0
  exact pa_sound hder PAControls.env0 htrue

theorem pa_not_derives_neg_markedNotEventuallySilent
    (M : Spec.Machine) (qMark : Nat) (symMark : Bool)
    (h : MarkedBeepsInfinitelyOften M qMark symMark) :
    ¬ Spec.PA.Derives (.neg (markedNotEventuallySilentForm M qMark symMark)) := by
  intro hder
  have htrue := (markedNotEventuallySilentForm_exact M qMark symMark).mpr h PAControls.env0
  exact pa_sound hder PAControls.env0 htrue

theorem pa_not_derives_neg_marked_infinitely_many_times
    (M : Spec.Machine) (qMark : Nat) (symMark : Bool)
    (h : MarkedBeepsInfinitelyManyTimes M qMark symMark) :
    ¬ Spec.PA.Derives (.neg (markedBeepsInfinitelyManyTimesForm M qMark symMark)) := by
  intro hder
  have htrue := (markedBeepsInfinitelyManyTimesForm_exact M qMark symMark).mpr h PAControls.env0
  exact pa_sound hder PAControls.env0 htrue

/-! ## 5. `< ε₀` Bounding & Unprovability Criteria for Marked Transitions -/

theorem markedSeenByForm_is_sigma1 (M : Spec.Machine) (qMark : Nat) (symMark : Bool) :
    Sigma1Form (markedSeenByForm M qMark symMark (.var 0) (.var 1)) :=
  MarkedPAControls.sigma1_markedSeenByForm M qMark symMark (.var 0) (.var 1)
    (by simp [Spec.PA.Term.vars])

theorem markedBeepsInfinitelyOftenBody_is_sigma1
    (M : Spec.Machine) (qMark : Nat) (symMark : Bool) :
    Sigma1Form (.and (.le (.var 0) (.var 1)) (markedBeepAtForm M qMark symMark (.var 1))) :=
  .and (.le _ _) (MarkedPAControls.sigma1_markedBeepAtForm M qMark symMark (.var 1)
    (by simp [Spec.PA.Term.vars]))

theorem pa_unprovable_marked_infinitely_often
    (M : Spec.Machine) (qMark : Nat) (symMark : Bool)
    (hDesert : ∀ α : Ordinal.E0, ∃ N : Nat, 1 ≤ N ∧
      ∀ t : Nat, N ≤ t → t ≤ Ordinal.E0.F α N → ¬ MarkedBeepAt M qMark symMark t) :
    ¬ Spec.PA.Derives (markedBeepsInfinitelyOftenForm M qMark symMark) := by
  intro hDer
  have hFree : ∀ v ∈ (Spec.PA.Form.and (.le (.var 0) (.var 1))
      (markedBeepAtForm M qMark symMark (.var 1))).freeVars, v = 0 ∨ v = 1 := by
    intro v hv
    simp only [Spec.PA.Form.and, Spec.PA.Form.le, Spec.PA.Form.freeVars,
               List.mem_append, Spec.PA.Term.vars] at hv
    rcases hv with hle | hb
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hle
      exact hle
    · have h1 := MarkedPAControls.freeVars_markedBeepAtForm_subset hb
      simp only [Spec.PA.Term.vars, List.mem_cons, List.not_mem_nil, or_false] at h1
      exact .inr h1
  obtain ⟨α, hBound⟩ := pa_derives_pi02_bounded_pos
    (markedBeepsInfinitelyOftenBody_is_sigma1 M qMark symMark) hFree hDer
  obtain ⟨N, hN1, hNoBeep⟩ := hDesert α
  obtain ⟨t, ht_le, hHolds⟩ := hBound N hN1
  let env01 : Spec.PA.Env := (Spec.PA.Env.update (fun _ => 0) 0 N).update 1 t
  have hAnd := (PATrace.and_holds env01 _ _).mp
    (hHolds env01 (by simp [env01, Spec.PA.Env.update]) (by simp [env01, Spec.PA.Env.update]))
  have hNt : N ≤ t := by
    have hle := (PATrace.le_holds env01 _ _).mp hAnd.1
    simpa [env01, Spec.PA.Term.eval, Spec.PA.Env.update] using hle
  have hBeep : MarkedBeepAt M qMark symMark t :=
    (markedBeepAtForm_exact M qMark symMark t env01 (by simp [env01, Spec.PA.Env.update])).mp hAnd.2
  exact hNoBeep t hNt ht_le hBeep

theorem pa_unprovable_marked_infinitely_many_times
    (M : Spec.Machine) (qMark : Nat) (symMark : Bool)
    (hGrowth : ∀ α : Ordinal.E0, ∃ n : Nat, 1 ≤ n ∧
      markedBeepCount M qMark symMark (Ordinal.E0.F α n) ≤ n) :
    ¬ Spec.PA.Derives (markedBeepsInfinitelyManyTimesForm M qMark symMark) := by
  intro hDer
  obtain ⟨α, hBound⟩ := pa_derives_pi02_bounded_pos
    (markedSeenByForm_is_sigma1 M qMark symMark)
    (MarkedPAControls.freeVars_markedSeenByForm_var01 M qMark symMark)
    hDer
  obtain ⟨n, hn1, hDom⟩ := hGrowth α
  obtain ⟨t, ht_le, hHolds⟩ := hBound n hn1
  let env01 : Spec.PA.Env := (Spec.PA.Env.update (fun _ => 0) 0 n).update 1 t
  have hlt : n < markedBeepCount M qMark symMark t :=
    (markedSeenByForm_exact M qMark symMark n t env01
      (by simp [env01, Spec.PA.Env.update]) (by simp [env01, Spec.PA.Env.update])).mp
      (hHolds env01 (by simp [env01, Spec.PA.Env.update]) (by simp [env01, Spec.PA.Env.update]))
  have hmono := MarkedPATrace.markedBeepCount_mono M qMark symMark ht_le
  omega

/-! ## 6. General Marked Padded-Worm Engine (`Worm.SimulatesMarkedPaddedWorm`) -/

namespace Worm

open BeeperPA.Ordinal
open BeeperPA.Ordinal.E0
open BeeperPA.Worm.OrdinalExtra

/-- General TM-to-padded-worm simulation certificate for a marked transition `(qMark, symMark)`,
    identical to `Worm.SimulatesPaddedWorm` except `Spec.BeepAt M qBeep t` is replaced by
    `MarkedBeepAt M qMark symMark t`. -/
structure SimulatesMarkedPaddedWorm (M : Spec.Machine) (qMark : Nat) (symMark : Bool) where
  /-- Dispatch timestamps `tDisp 0 < tDisp 1 < ...` along `Spec.run M`. -/
  tDisp : Nat → Nat
  /-- Worm `U j` represented on the tape at dispatch `j`. -/
  U : Nat → Worm
  /-- Initial seed `initSeed ≥ 1` and trailing-zero padding `initPad` at dispatch `0`. -/
  initSeed : Nat
  initPad : Nat
  hInitSeed : 1 ≤ initSeed
  hInitWorm : U 0 = [initSeed] ++ List.replicate initPad 0
  /-- Polynomial dispatch step-count parameters `(C_step, d_step)`. -/
  C_step : Nat
  d_step : Nat
  /-- Strict timestamp progress and polynomial step bound per dispatch. -/
  hStepTime : ∀ j : Nat,
    tDisp j < tDisp (j + 1) ∧
    tDisp (j + 1) - tDisp j ≤ C_step * (wormSize (U j) + 2) ^ d_step
  /-- Positive dispatch (`isAllZero (U j) = false`): zero marked beeps in `[tDisp j, tDisp (j + 1))`
      and padded candidate transition `U (j + 1) = cand Y m ++ replicate p 0` with `z + 1 ≤ m`. -/
  hPos : ∀ j : Nat, isAllZero (U j) = false →
    (∀ t : Nat, tDisp j ≤ t → t < tDisp (j + 1) → ¬ MarkedBeepAt M qMark symMark t) ∧
    let (Y, z) := splitTrailingZeros (U j)
    ∃ m p : Nat, z + 1 ≤ m ∧ U (j + 1) = cand Y m ++ List.replicate p 0
  /-- Restart dispatch (`isAllZero (U j) = true`): at least one marked beep in
      `[tDisp j, tDisp (j + 1))`, `(U j).length ≤ tDisp j`, and
      `U (j + 1) = [k'] ++ replicate p' 0` with `(U j).length ≤ k'`. -/
  hRestart : ∀ j : Nat, isAllZero (U j) = true →
    (∃ t : Nat, tDisp j ≤ t ∧ t < tDisp (j + 1) ∧ MarkedBeepAt M qMark symMark t) ∧
    (U j).length ≤ tDisp j ∧
    ∃ k' p' : Nat, (U j).length ≤ k' ∧ U (j + 1) = [k'] ++ List.replicate p' 0

namespace SimulatesMarkedPaddedWorm

section
variable {M : Spec.Machine} {qMark : Nat} {symMark : Bool}

def nextRestartDist (sim : SimulatesMarkedPaddedWorm M qMark symMark) (s : Nat) : Nat :=
  if hall : isAllZero (sim.U s) = true then 0
  else
    have hlt : ord (splitTrailingZeros (sim.U (s + 1))).1 < ord (splitTrailingZeros (sim.U s)).1 := by
      simp only [Bool.not_eq_true] at hall
      have hspec := splitTrailingZeros_spec (sim.U s)
      have hst := (sim.hPos s hall).2
      rcases hsp : splitTrailingZeros (sim.U s) with ⟨Y, z⟩
      simp only [hsp] at hspec hst ⊢
      have hstrip : isStripped Y = true := by
        rcases hspec.2 with ⟨_, ha, _⟩ | ⟨hs, _⟩
        · rw [hall] at ha; cases ha
        · exact hs
      obtain ⟨m, p, _, heq⟩ := hst
      rw [heq]
      exact ord_stripped_cand_lt hstrip m p
    1 + nextRestartDist sim (s + 1)
termination_by ord (splitTrailingZeros (sim.U s)).1

theorem nextRestartDist_spec (sim : SimulatesMarkedPaddedWorm M qMark symMark) (s : Nat) :
    let D := sim.nextRestartDist s
    IsPaddedBattle (fun i => sim.U (s + i)) D ∧
    ∀ i < D, isAllZero (sim.U (s + i)) = false := by
  by_cases hall : isAllZero (sim.U s) = true
  · have hD : sim.nextRestartDist s = 0 := by rw [nextRestartDist]; simp [hall]
    dsimp only
    rw [hD]
    exact ⟨⟨(fun _ hi => nomatch hi), by simpa using hall⟩, (fun _ hi => nomatch hi)⟩
  · simp only [Bool.not_eq_true] at hall
    have hspec0 := splitTrailingZeros_spec (sim.U s)
    have hst0 := (sim.hPos s hall).2
    rcases hsp0 : splitTrailingZeros (sim.U s) with ⟨Y0, z0⟩
    simp only [hsp0] at hspec0 hst0
    have hstrip0 : isStripped Y0 = true := by
      rcases hspec0.2 with ⟨_, ha, _⟩ | ⟨hs, _⟩
      · rw [hall] at ha; cases ha
      · exact hs
    obtain ⟨m0, p0, hm0, heq0⟩ := hst0
    have hlt : ord (splitTrailingZeros (sim.U (s + 1))).1 < ord (splitTrailingZeros (sim.U s)).1 := by
      simp only [hsp0, heq0]
      exact ord_stripped_cand_lt hstrip0 m0 p0
    have hD : sim.nextRestartDist s = 1 + sim.nextRestartDist (s + 1) := by
      rw [nextRestartDist]; simp [hall]
    obtain ⟨⟨ih_step, ih_end⟩, ih_false⟩ := nextRestartDist_spec sim (s + 1)
    dsimp only at ih_step ih_end ⊢
    rw [hD]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro i hi
      cases i with
      | zero =>
        simp only [Nat.add_zero, hsp0]
        exact ⟨hstrip0, m0, p0, hm0, heq0⟩
      | succ j =>
        have hj : j < sim.nextRestartDist (s + 1) := by omega
        have hsj : s + (j + 1) = (s + 1) + j := by omega
        have hsj1 : s + (j + 1 + 1) = (s + 1) + (j + 1) := by omega
        have ihj := ih_step j hj
        dsimp only at ihj ⊢
        rw [hsj, hsj1]
        exact ihj
    · have hsend : s + (1 + sim.nextRestartDist (s + 1)) = (s + 1) + sim.nextRestartDist (s + 1) := by omega
      dsimp only
      rw [hsend]; exact ih_end
    · intro i hi
      cases i with
      | zero => simpa using hall
      | succ j =>
        have hsj : s + (j + 1) = (s + 1) + j := by omega
        rw [hsj]
        exact ih_false j (by omega)
termination_by ord (splitTrailingZeros (sim.U s)).1

def battleStartIdx (sim : SimulatesMarkedPaddedWorm M qMark symMark) : Nat → Nat
  | 0 => 0
  | b + 1 =>
    let start_b := battleStartIdx sim b
    start_b + sim.nextRestartDist start_b + 1

def restartIdx (sim : SimulatesMarkedPaddedWorm M qMark symMark) (b : Nat) : Nat :=
  sim.battleStartIdx b + sim.nextRestartDist (sim.battleStartIdx b)

def battleZeroLen (sim : SimulatesMarkedPaddedWorm M qMark symMark) (b : Nat) : Nat :=
  (sim.U (sim.restartIdx b)).length

theorem battleStartIdx_succ (sim : SimulatesMarkedPaddedWorm M qMark symMark) (b : Nat) :
    sim.battleStartIdx (b + 1) = sim.restartIdx b + 1 := rfl

theorem restartIdx_isAllZero (sim : SimulatesMarkedPaddedWorm M qMark symMark) (b : Nat) :
    isAllZero (sim.U (sim.restartIdx b)) = true :=
  (sim.nextRestartDist_spec (sim.battleStartIdx b)).1.2

theorem battle_isPaddedBattle (sim : SimulatesMarkedPaddedWorm M qMark symMark) (b : Nat) :
    IsPaddedBattle (fun i => sim.U (sim.battleStartIdx b + i))
      (sim.nextRestartDist (sim.battleStartIdx b)) :=
  (sim.nextRestartDist_spec (sim.battleStartIdx b)).1

theorem battle_pos_between (sim : SimulatesMarkedPaddedWorm M qMark symMark) (b : Nat) {j : Nat}
    (hlo : sim.battleStartIdx b ≤ j) (hhi : j < sim.restartIdx b) :
    isAllZero (sim.U j) = false := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hlo
  unfold restartIdx at hhi
  exact (sim.nextRestartDist_spec (sim.battleStartIdx b)).2 i (by omega)

theorem tDisp_strictMono (sim : SimulatesMarkedPaddedWorm M qMark symMark) {a b : Nat} (h : a < b) :
    sim.tDisp a < sim.tDisp b := by
  induction h with
  | refl => exact (sim.hStepTime a).1
  | @step m _ ih => exact Nat.lt_trans ih (sim.hStepTime m).1

theorem tDisp_mono (sim : SimulatesMarkedPaddedWorm M qMark symMark) {a b : Nat} (h : a ≤ b) :
    sim.tDisp a ≤ sim.tDisp b := by
  rcases Nat.eq_or_lt_of_le h with rfl | hlt
  · exact Nat.le_refl _
  · exact Nat.le_of_lt (sim.tDisp_strictMono hlt)

theorem idx_le_tDisp (sim : SimulatesMarkedPaddedWorm M qMark symMark) : (j : Nat) → j ≤ sim.tDisp j
  | 0 => Nat.zero_le _
  | j + 1 => Nat.lt_of_le_of_lt (idx_le_tDisp sim j) (sim.hStepTime j).1

theorem restartIdx_strictMono_step (sim : SimulatesMarkedPaddedWorm M qMark symMark) (b : Nat) :
    sim.restartIdx b < sim.restartIdx (b + 1) := by
  conv => rhs; unfold restartIdx; rw [sim.battleStartIdx_succ b]
  omega

theorem idx_le_restartIdx (sim : SimulatesMarkedPaddedWorm M qMark symMark) :
    (b : Nat) → b ≤ sim.restartIdx b
  | 0 => Nat.zero_le _
  | b + 1 => Nat.lt_of_le_of_lt (idx_le_restartIdx sim b) (sim.restartIdx_strictMono_step b)

theorem beepsInfinitelyOften (sim : SimulatesMarkedPaddedWorm M qMark symMark) :
    MarkedBeepsInfinitelyOften M qMark symMark := by
  intro N
  let j := sim.restartIdx N
  have hall : isAllZero (sim.U j) = true := sim.restartIdx_isAllZero N
  obtain ⟨t, ht_lo, _, hbeep⟩ := (sim.hRestart j hall).1
  have hN_le_j : N ≤ j := sim.idx_le_restartIdx N
  have hj_le_tDisp : j ≤ sim.tDisp j := sim.idx_le_tDisp j
  exact ⟨t, Nat.le_trans hN_le_j (Nat.le_trans hj_le_tDisp ht_lo), hbeep⟩

theorem markedBeepCount_ge_restarts (sim : SimulatesMarkedPaddedWorm M qMark symMark) : (b : Nat) →
    b + 1 ≤ markedBeepCount M qMark symMark (sim.tDisp (sim.restartIdx b + 1))
  | 0 => by
    obtain ⟨t, ht_lo, ht_hi, hbeep⟩ :=
      (sim.hRestart (sim.restartIdx 0) (sim.restartIdx_isAllZero 0)).1
    have hinc := MarkedPATrace.markedBeepCount_inc_of_beepAt M qMark symMark ht_lo ht_hi hbeep
    omega
  | b + 1 => by
    have ih := markedBeepCount_ge_restarts sim b
    have hle_idx : sim.restartIdx b + 1 ≤ sim.restartIdx (b + 1) := by
      unfold restartIdx
      rw [sim.battleStartIdx_succ b]
      exact Nat.le_add_right _ _
    have hle_t := sim.tDisp_mono hle_idx
    have hmon := MarkedPATrace.markedBeepCount_mono M qMark symMark hle_t
    obtain ⟨t, ht_lo, ht_hi, hbeep⟩ :=
      (sim.hRestart (sim.restartIdx (b + 1)) (sim.restartIdx_isAllZero (b + 1))).1
    have hinc := MarkedPATrace.markedBeepCount_inc_of_beepAt M qMark symMark ht_lo ht_hi hbeep
    omega

theorem beepsInfinitelyManyTimes (sim : SimulatesMarkedPaddedWorm M qMark symMark) :
    MarkedBeepsInfinitelyManyTimes M qMark symMark := by
  intro n
  exact ⟨sim.tDisp (sim.restartIdx n + 1), sim.markedBeepCount_ge_restarts n⟩

theorem quiet_across_dispatches (sim : SimulatesMarkedPaddedWorm M qMark symMark)
    {a b : Nat} (hab : a ≤ b)
    (hpos_range : ∀ j : Nat, a ≤ j → j < b → isAllZero (sim.U j) = false) :
    ∀ t : Nat, sim.tDisp a ≤ t → t < sim.tDisp b → ¬ MarkedBeepAt M qMark symMark t := by
  induction hab with
  | refl => intro _ hlo hhi; omega
  | @step m ham ih =>
    intro t hlo hhi
    rcases Nat.lt_or_ge t (sim.tDisp m) with hlt_m | hge_m
    · exact ih (fun j h1 h2 => hpos_range j h1 (Nat.lt_succ_of_lt h2)) t hlo hlt_m
    · have hall_m : isAllZero (sim.U m) = false := hpos_range m ham (Nat.lt_succ_self m)
      exact (sim.hPos m hall_m).1 t hge_m hhi

theorem quiet_during_battle (sim : SimulatesMarkedPaddedWorm M qMark symMark) (b : Nat) :
    ∀ t : Nat, sim.tDisp (sim.battleStartIdx b) ≤ t → t < sim.tDisp (sim.restartIdx b) →
      ¬ MarkedBeepAt M qMark symMark t := by
  apply sim.quiet_across_dispatches (by unfold restartIdx; exact Nat.le_add_right _ _)
  intro j hlo hhi
  exact sim.battle_pos_between b hlo hhi

theorem battle_cumulative_bounds (sim : SimulatesMarkedPaddedWorm M qMark symMark) : (b : Nat) →
    b + 3 ≤ sim.battleZeroLen b ∧
    (∀ s ≤ sim.restartIdx b, wormSize (sim.U s) ≤ sim.battleZeroLen b) ∧
    sim.restartIdx b + 1 ≤ (b + 1) * (sim.battleZeroLen b + 1)
  | 0 => by
    have hb0 := sim.battle_isPaddedBattle 0
    let D0 := sim.nextRestartDist 0
    have hD0_pos : 1 ≤ D0 := by
      rcases Nat.eq_or_lt_of_le (Nat.zero_le D0) with h0 | hpos
      · have hall0 : isAllZero (sim.U 0) = true := by
          have h := hb0.2
          dsimp only [battleStartIdx] at h
          dsimp only [D0] at h0
          rw [Nat.zero_add, ← h0] at h
          exact h
        rw [sim.hInitWorm] at hall0
        simp only [List.cons_append, isAllZero, Bool.and_eq_true, beq_iff_eq] at hall0
        have := sim.hInitSeed; omega
      · exact hpos
    have hbounds := hb0.bounds_by_end
    dsimp only [battleStartIdx] at hbounds
    simp only [Nat.zero_add] at hbounds
    have hζ0_eq : (sim.U (sim.nextRestartDist 0)).length = sim.battleZeroLen 0 := by
      unfold battleZeroLen restartIdx
      dsimp only [battleStartIdx]
      simp only [Nat.zero_add]
    rw [hζ0_eq] at hbounds
    have hsz0 : sim.initSeed + 1 ≤ wormSize (sim.U 0) := by
      rw [sim.hInitWorm, wormSize_append, wormSize_singleton, wormSize_replicate_zero]
      omega
    have hseed1 := sim.hInitSeed
    dsimp only [D0] at hD0_pos
    refine ⟨by omega, ?_, ?_⟩
    · intro s hs
      unfold restartIdx at hs
      dsimp only [battleStartIdx] at hs
      simp only [Nat.zero_add] at hs
      exact hbounds.2 s hs
    · unfold restartIdx
      dsimp only [battleStartIdx]
      simp only [Nat.zero_add, Nat.one_mul]
      omega
  | b + 1 => by
    obtain ⟨ih_ge, ih_sz, ih_cnt⟩ := battle_cumulative_bounds sim b
    obtain ⟨k', p', hk', hU_start⟩ :=
      (sim.hRestart (sim.restartIdx b) (sim.restartIdx_isAllZero b)).2.2
    have hζb_le_k' : sim.battleZeroLen b ≤ k' := hk'
    have hk'1 : 1 ≤ k' := by omega
    have hb1 := sim.battle_isPaddedBattle (b + 1)
    let Db1 := sim.nextRestartDist (sim.battleStartIdx (b + 1))
    have hDb1_pos : 1 ≤ Db1 := by
      rcases Nat.eq_or_lt_of_le (Nat.zero_le Db1) with h0 | hpos
      · have hall1 : isAllZero (sim.U (sim.battleStartIdx (b + 1))) = true := by
          have h := hb1.2
          dsimp only [Db1] at h0
          rwa [← h0, Nat.add_zero] at h
        rw [sim.battleStartIdx_succ b, hU_start] at hall1
        simp only [List.cons_append, isAllZero, Bool.and_eq_true, beq_iff_eq] at hall1
        omega
      · exact hpos
    have hbounds1 := hb1.bounds_by_end
    have hζb1_eq :
        (sim.U (sim.battleStartIdx (b + 1) + sim.nextRestartDist (sim.battleStartIdx (b + 1)))).length =
        sim.battleZeroLen (b + 1) := rfl
    rw [hζb1_eq] at hbounds1
    have hsz_start1 : k' + 1 ≤ wormSize (sim.U (sim.battleStartIdx (b + 1))) := by
      rw [sim.battleStartIdx_succ b, hU_start, wormSize_append, wormSize_singleton, wormSize_replicate_zero]
      omega
    have h1_fst := hbounds1.1
    simp only [Nat.add_zero] at h1_fst
    dsimp only [Db1] at hDb1_pos
    have hζ_grow : sim.battleZeroLen b + 2 ≤ sim.battleZeroLen (b + 1) := by omega
    refine ⟨by omega, ?_, ?_⟩
    · intro s hs
      rcases Nat.lt_or_ge (sim.restartIdx b) s with hgt_prev | hle_prev
      · have hlo : sim.battleStartIdx (b + 1) ≤ s := by
          rw [sim.battleStartIdx_succ b]; omega
        obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hlo
        have hi_le : i ≤ sim.nextRestartDist (sim.battleStartIdx (b + 1)) := by
          unfold restartIdx at hs; omega
        exact hbounds1.2 i hi_le
      · exact Nat.le_trans (ih_sz s hle_prev) (by omega)
    · have hcnt1 : sim.restartIdx (b + 1) + 1 =
                   (sim.restartIdx b + 1) + (sim.nextRestartDist (sim.battleStartIdx (b + 1)) + 1) := by
        conv => lhs; arg 1; unfold restartIdx
        conv => lhs; arg 1; arg 1; rw [sim.battleStartIdx_succ b]
        exact Nat.add_assoc _ _ 1
      have hDb1_le : sim.nextRestartDist (sim.battleStartIdx (b + 1)) + 1 ≤ sim.battleZeroLen (b + 1) + 1 := by
        omega
      have hprev_le : (b + 1) * (sim.battleZeroLen b + 1) ≤ (b + 1) * (sim.battleZeroLen (b + 1) + 1) :=
        Nat.mul_le_mul_left (b + 1) (by omega)
      rw [hcnt1, Nat.succ_mul]
      omega

theorem tDisp_bound_by_max_size (sim : SimulatesMarkedPaddedWorm M qMark symMark) {M_sz : Nat} :
    (n : Nat) → (∀ s < n, wormSize (sim.U s) ≤ M_sz) →
    sim.tDisp n ≤ sim.tDisp 0 + n * (sim.C_step * (M_sz + 2) ^ sim.d_step)
  | 0, _ => by simp
  | n + 1, hsz => by
    have ih := tDisp_bound_by_max_size sim n (fun s hs => hsz s (Nat.lt_succ_of_lt hs))
    have hstep := (sim.hStepTime n).2
    have hpow : (wormSize (sim.U n) + 2) ^ sim.d_step ≤ (M_sz + 2) ^ sim.d_step := by
      have hle_n : wormSize (sim.U n) + 2 ≤ M_sz + 2 :=
        Nat.add_le_add_right (hsz n (Nat.lt_succ_self n)) 2
      clear ih hstep hsz
      induction sim.d_step with
      | zero => simp
      | succ d' ihd => rw [Nat.pow_succ, Nat.pow_succ]; exact Nat.mul_le_mul ihd hle_n
    have hmul : sim.C_step * (wormSize (sim.U n) + 2) ^ sim.d_step ≤
                sim.C_step * (M_sz + 2) ^ sim.d_step :=
      Nat.mul_le_mul_left sim.C_step hpow
    rw [Nat.succ_mul]
    omega

theorem exists_super_F_quiet_battle (sim : SimulatesMarkedPaddedWorm M qMark symMark) (α : E0) :
    ∃ b : Nat,
      let N := sim.tDisp (sim.restartIdx b + 1)
      let T := sim.tDisp (sim.restartIdx (b + 1))
      N ≤ T ∧ F α N < T ∧ ∀ t : Nat, N ≤ t → t < T → ¬ MarkedBeepAt M qMark symMark t := by
  let C_tot := sim.tDisp 0 + sim.C_step + 1
  let d_tot := sim.d_step + 2
  obtain ⟨K0, hK0⟩ := paddedBattle_dominates_F α C_tot d_tot
  let b := K0
  refine ⟨b, ?_⟩
  dsimp only
  obtain ⟨hb_ge, hb_sz, hb_cnt⟩ := sim.battle_cumulative_bounds b
  obtain ⟨k', p', hk', hU_start⟩ :=
    (sim.hRestart (sim.restartIdx b) (sim.restartIdx_isAllZero b)).2.2
  have hζb_le_k' : sim.battleZeroLen b ≤ k' := hk'
  have hK0_le_k' : K0 ≤ k' := by dsimp only [b] at hb_ge hζb_le_k'; omega
  have hidx_le : sim.restartIdx b + 1 ≤ sim.restartIdx (b + 1) := by
    unfold restartIdx; rw [sim.battleStartIdx_succ b]; exact Nat.le_add_right _ _
  have hN_le_T := sim.tDisp_mono hidx_le
  have hN_ub : sim.tDisp (sim.restartIdx b + 1) ≤ C_tot * (k' + 10) ^ d_tot + C_tot := by
    have ht1 := sim.tDisp_bound_by_max_size (M_sz := k') (sim.restartIdx b + 1)
      (fun s hs => Nat.le_trans (hb_sz s (by omega)) hζb_le_k')
    have hcnt_k : sim.restartIdx b + 1 ≤ (k' + 10) * (k' + 10) := by
      have h1 : b + 1 ≤ k' + 10 := by omega
      have h2 : sim.battleZeroLen b + 1 ≤ k' + 10 := by omega
      exact Nat.le_trans hb_cnt (Nat.mul_le_mul h1 h2)
    have hpow_k : (k' + 2) ^ sim.d_step ≤ (k' + 10) ^ sim.d_step := by
      have hle10 : k' + 2 ≤ k' + 10 := by omega
      clear ht1 hcnt_k hK0
      induction sim.d_step with
      | zero => simp
      | succ d' ihd => rw [Nat.pow_succ, Nat.pow_succ]; exact Nat.mul_le_mul ihd hle10
    have hterm_le : (sim.restartIdx b + 1) * (sim.C_step * (k' + 2) ^ sim.d_step) ≤
                    sim.C_step * (k' + 10) ^ d_tot := by
      have hmul1 : (sim.restartIdx b + 1) * (sim.C_step * (k' + 2) ^ sim.d_step) ≤
                   ((k' + 10) * (k' + 10)) * (sim.C_step * (k' + 10) ^ sim.d_step) :=
        Nat.mul_le_mul hcnt_k (Nat.mul_le_mul_left sim.C_step hpow_k)
      have hrew : ((k' + 10) * (k' + 10)) * (sim.C_step * (k' + 10) ^ sim.d_step) =
                  sim.C_step * (k' + 10) ^ d_tot := by
        dsimp only [d_tot]
        rw [Nat.pow_succ, Nat.pow_succ]
        rw [← Nat.mul_assoc, Nat.mul_comm ((k' + 10) * (k' + 10)) sim.C_step]
        rw [Nat.mul_assoc, Nat.mul_assoc]
        congr 1
        rw [Nat.mul_comm (k' + 10) ((k' + 10) ^ sim.d_step), ← Nat.mul_assoc,
            Nat.mul_comm (k' + 10) ((k' + 10) ^ sim.d_step)]
      rwa [hrew] at hmul1
    have hC_mul : sim.C_step * (k' + 10) ^ d_tot ≤ C_tot * (k' + 10) ^ d_tot :=
      Nat.mul_le_mul_right _ (by dsimp only [C_tot]; omega)
    have h0_le : sim.tDisp 0 ≤ C_tot := by dsimp only [C_tot]; omega
    omega
  have hb_next := sim.battle_isPaddedBattle (b + 1)
  have hW0_next : (fun i => sim.U (sim.battleStartIdx (b + 1) + i)) 0 =
                  [k'] ++ List.replicate p' 0 := by
    simp only [Nat.add_zero, sim.battleStartIdx_succ b, hU_start]
  have hdom : F α (C_tot * (k' + 10) ^ d_tot + C_tot) < sim.battleZeroLen (b + 1) :=
    hK0 k' hK0_le_k' p' (sim.nextRestartDist (sim.battleStartIdx (b + 1)))
      (fun i => sim.U (sim.battleStartIdx (b + 1) + i)) hW0_next hb_next
  have hT_lb : sim.battleZeroLen (b + 1) ≤ sim.tDisp (sim.restartIdx (b + 1)) :=
    (sim.hRestart (sim.restartIdx (b + 1)) (sim.restartIdx_isAllZero (b + 1))).2.1
  have hF_lt_T : F α (sim.tDisp (sim.restartIdx b + 1)) < sim.tDisp (sim.restartIdx (b + 1)) :=
    Nat.lt_of_le_of_lt (F_mono α hN_ub) (Nat.lt_of_lt_of_le hdom hT_lb)
  refine ⟨hN_le_T, hF_lt_T, ?_⟩
  intro t hlo hhi
  exact sim.quiet_during_battle (b + 1) t (by rwa [sim.battleStartIdx_succ b]) hhi

theorem quiet_window (sim : SimulatesMarkedPaddedWorm M qMark symMark) (α : E0) :
    ∃ N T : Nat, F α N < T ∧ ∀ t : Nat, N ≤ t → t < T → ¬ MarkedBeepAt M qMark symMark t := by
  obtain ⟨b, _, hF_lt, hquiet⟩ := sim.exists_super_F_quiet_battle α
  exact ⟨sim.tDisp (sim.restartIdx b + 1), sim.tDisp (sim.restartIdx (b + 1)), hF_lt, hquiet⟩

theorem count_growth (sim : SimulatesMarkedPaddedWorm M qMark symMark) (α : E0) :
    ∃ n t : Nat, (∀ u : Nat, n < markedBeepCount M qMark symMark u → t ≤ u) ∧ F α n < t := by
  obtain ⟨b, hN_le_T, hF_lt, hquiet⟩ := sim.exists_super_F_quiet_battle α
  let N := sim.tDisp (sim.restartIdx b + 1)
  let T := sim.tDisp (sim.restartIdx (b + 1))
  let n := markedBeepCount M qMark symMark N
  have hn_le_N : n ≤ N := MarkedPATrace.markedBeepCount_le_time M qMark symMark N
  have hcnt_T : markedBeepCount M qMark symMark T = n :=
    MarkedPATrace.markedBeepCount_eq_of_quiet M qMark symMark hN_le_T hquiet
  refine ⟨n, T, ?_, Nat.lt_of_le_of_lt (F_mono α hn_le_N) hF_lt⟩
  intro u hgt
  rcases Nat.lt_or_ge u T with hlt_T | hge_T
  · have hmon := MarkedPATrace.markedBeepCount_mono M qMark symMark (Nat.le_of_lt hlt_T)
    rw [hcnt_T] at hmon
    omega
  · exact hge_T

end

/-- Convenience constructor when dispatch `0` starts on an all-zero worm `0^{z_0}` (e.g. `[]`)
    so dispatch `1` enters `[k_1] ++ 0^{p_1}` with `1 ≤ k_1`. -/
def ofAllZeroBoot {M : Spec.Machine} {qMark : Nat} {symMark : Bool}
    (tDisp : Nat → Nat) (U : Nat → Worm)
    (k1 p1 : Nat) (hk1 : 1 ≤ k1) (hU1 : U 1 = [k1] ++ List.replicate p1 0)
    (C_step d_step : Nat)
    (hStepTime : ∀ j : Nat,
      tDisp (j + 1) < tDisp (j + 2) ∧
      tDisp (j + 2) - tDisp (j + 1) ≤ C_step * (wormSize (U (j + 1)) + 2) ^ d_step)
    (hPos : ∀ j : Nat, isAllZero (U (j + 1)) = false →
      (∀ t : Nat, tDisp (j + 1) ≤ t → t < tDisp (j + 2) → ¬ MarkedBeepAt M qMark symMark t) ∧
      let (Y, z) := splitTrailingZeros (U (j + 1))
      ∃ m p : Nat, z + 1 ≤ m ∧ U (j + 2) = cand Y m ++ List.replicate p 0)
    (hRestart : ∀ j : Nat, isAllZero (U (j + 1)) = true →
      (∃ t : Nat, tDisp (j + 1) ≤ t ∧ t < tDisp (j + 2) ∧ MarkedBeepAt M qMark symMark t) ∧
      (U (j + 1)).length ≤ tDisp (j + 1) ∧
      ∃ k' p' : Nat, (U (j + 1)).length ≤ k' ∧ U (j + 2) = [k'] ++ List.replicate p' 0) :
    SimulatesMarkedPaddedWorm M qMark symMark where
  tDisp := fun j => tDisp (j + 1)
  U := fun j => U (j + 1)
  initSeed := k1
  initPad := p1
  hInitSeed := hk1
  hInitWorm := hU1
  C_step := C_step
  d_step := d_step
  hStepTime := hStepTime
  hPos := hPos
  hRestart := hRestart

end SimulatesMarkedPaddedWorm

end Worm

/-! ## 7. Master PA-Independence Theorems for Marked Padded-Worm Machines -/

theorem marked_padded_worm_beeps_infinitely_often
    {M : Spec.Machine} {qMark : Nat} {symMark : Bool}
    (sim : Worm.SimulatesMarkedPaddedWorm M qMark symMark) :
    MarkedBeepsInfinitelyOften M qMark symMark :=
  sim.beepsInfinitelyOften

theorem marked_padded_worm_beeps_infinitely_many_times
    {M : Spec.Machine} {qMark : Nat} {symMark : Bool}
    (sim : Worm.SimulatesMarkedPaddedWorm M qMark symMark) :
    MarkedBeepsInfinitelyManyTimes M qMark symMark :=
  sim.beepsInfinitelyManyTimes

theorem marked_padded_worm_infinitely_often_sentence_true
    {M : Spec.Machine} {qMark : Nat} {symMark : Bool}
    (sim : Worm.SimulatesMarkedPaddedWorm M qMark symMark) :
    Spec.PA.SentenceTrue (markedBeepsInfinitelyOftenForm M qMark symMark) :=
  (markedBeepsInfinitelyOftenForm_exact M qMark symMark).mpr sim.beepsInfinitelyOften

theorem marked_padded_worm_notEventuallySilent_sentence_true
    {M : Spec.Machine} {qMark : Nat} {symMark : Bool}
    (sim : Worm.SimulatesMarkedPaddedWorm M qMark symMark) :
    Spec.PA.SentenceTrue (markedNotEventuallySilentForm M qMark symMark) :=
  (markedNotEventuallySilentForm_exact M qMark symMark).mpr sim.beepsInfinitelyOften

theorem marked_padded_worm_infinitely_many_times_sentence_true
    {M : Spec.Machine} {qMark : Nat} {symMark : Bool}
    (sim : Worm.SimulatesMarkedPaddedWorm M qMark symMark) :
    Spec.PA.SentenceTrue (markedBeepsInfinitelyManyTimesForm M qMark symMark) :=
  (markedBeepsInfinitelyManyTimesForm_exact M qMark symMark).mpr sim.beepsInfinitelyManyTimes

theorem marked_padded_worm_pa_not_derives_infinitely_often
    {M : Spec.Machine} {qMark : Nat} {symMark : Bool}
    (sim : Worm.SimulatesMarkedPaddedWorm M qMark symMark) :
    ¬ Spec.PA.Derives (markedBeepsInfinitelyOftenForm M qMark symMark) := by
  refine pa_unprovable_marked_infinitely_often M qMark symMark (fun α => ?_)
  obtain ⟨b, _, hF_lt_T, hquiet⟩ := sim.exists_super_F_quiet_battle α
  let N := sim.tDisp (sim.restartIdx b + 1)
  have hN1 : 1 ≤ N :=
    Nat.le_trans (by omega : 1 ≤ sim.restartIdx b + 1) (sim.idx_le_tDisp (sim.restartIdx b + 1))
  refine ⟨N, hN1, fun t hNt htF => ?_⟩
  exact hquiet t hNt (Nat.lt_of_le_of_lt htF hF_lt_T)

theorem marked_padded_worm_pa_not_derives_notEventuallySilent
    {M : Spec.Machine} {qMark : Nat} {symMark : Bool}
    (sim : Worm.SimulatesMarkedPaddedWorm M qMark symMark) :
    ¬ Spec.PA.Derives (markedNotEventuallySilentForm M qMark symMark) :=
  fun hDer => marked_padded_worm_pa_not_derives_infinitely_often sim
    (pa_derives_marked_infinitely_often_of_notEventuallySilent hDer)

theorem marked_padded_worm_pa_not_derives_infinitely_many_times
    {M : Spec.Machine} {qMark : Nat} {symMark : Bool}
    (sim : Worm.SimulatesMarkedPaddedWorm M qMark symMark) :
    ¬ Spec.PA.Derives (markedBeepsInfinitelyManyTimesForm M qMark symMark) := by
  refine pa_unprovable_marked_infinitely_many_times M qMark symMark (fun α => ?_)
  obtain ⟨b, hN_le_T, hF_lt_T, hquiet⟩ := sim.exists_super_F_quiet_battle α
  let N := sim.tDisp (sim.restartIdx b + 1)
  let T := sim.tDisp (sim.restartIdx (b + 1))
  let n := markedBeepCount M qMark symMark N
  have hn1 : 1 ≤ n :=
    Nat.le_trans (by omega : 1 ≤ b + 1) (sim.markedBeepCount_ge_restarts b)
  have hn_le_N : n ≤ N := MarkedPATrace.markedBeepCount_le_time M qMark symMark N
  have hF_le_T : Ordinal.E0.F α n ≤ T :=
    Nat.le_of_lt (Nat.lt_of_le_of_lt (e0_F_mono_right hn_le_N) hF_lt_T)
  have hcnt_T : markedBeepCount M qMark symMark T = n :=
    MarkedPATrace.markedBeepCount_eq_of_quiet M qMark symMark hN_le_T hquiet
  have hcnt_F : markedBeepCount M qMark symMark (Ordinal.E0.F α n) ≤ n :=
    Nat.le_trans (MarkedPATrace.markedBeepCount_mono M qMark symMark hF_le_T) (Nat.le_of_eq hcnt_T)
  exact ⟨n, hn1, hcnt_F⟩

theorem marked_padded_worm_pa_not_derives_neg_infinitely_often
    {M : Spec.Machine} {qMark : Nat} {symMark : Bool}
    (sim : Worm.SimulatesMarkedPaddedWorm M qMark symMark) :
    ¬ Spec.PA.Derives (.neg (markedBeepsInfinitelyOftenForm M qMark symMark)) :=
  pa_not_derives_neg_marked_infinitely_often M qMark symMark sim.beepsInfinitelyOften

theorem marked_padded_worm_pa_not_derives_neg_notEventuallySilent
    {M : Spec.Machine} {qMark : Nat} {symMark : Bool}
    (sim : Worm.SimulatesMarkedPaddedWorm M qMark symMark) :
    ¬ Spec.PA.Derives (.neg (markedNotEventuallySilentForm M qMark symMark)) :=
  pa_not_derives_neg_markedNotEventuallySilent M qMark symMark sim.beepsInfinitelyOften

theorem marked_padded_worm_pa_not_derives_neg_infinitely_many_times
    {M : Spec.Machine} {qMark : Nat} {symMark : Bool}
    (sim : Worm.SimulatesMarkedPaddedWorm M qMark symMark) :
    ¬ Spec.PA.Derives (.neg (markedBeepsInfinitelyManyTimesForm M qMark symMark)) :=
  pa_not_derives_neg_marked_infinitely_many_times M qMark symMark sim.beepsInfinitelyManyTimes

/-- Full first-order PA independence of `markedBeepsInfinitelyOftenForm M qMark symMark`. -/
theorem marked_padded_worm_pa_independent_infinitely_often
    {M : Spec.Machine} {qMark : Nat} {symMark : Bool}
    (sim : Worm.SimulatesMarkedPaddedWorm M qMark symMark) :
    ¬ Spec.PA.Derives (markedBeepsInfinitelyOftenForm M qMark symMark) ∧
    ¬ Spec.PA.Derives (.neg (markedBeepsInfinitelyOftenForm M qMark symMark)) :=
  ⟨marked_padded_worm_pa_not_derives_infinitely_often sim,
   marked_padded_worm_pa_not_derives_neg_infinitely_often sim⟩

/-- Full first-order PA independence of `markedNotEventuallySilentForm M qMark symMark`. -/
theorem marked_padded_worm_pa_independent_notEventuallySilent
    {M : Spec.Machine} {qMark : Nat} {symMark : Bool}
    (sim : Worm.SimulatesMarkedPaddedWorm M qMark symMark) :
    ¬ Spec.PA.Derives (markedNotEventuallySilentForm M qMark symMark) ∧
    ¬ Spec.PA.Derives (.neg (markedNotEventuallySilentForm M qMark symMark)) :=
  ⟨marked_padded_worm_pa_not_derives_notEventuallySilent sim,
   marked_padded_worm_pa_not_derives_neg_notEventuallySilent sim⟩

/-- Full first-order PA independence of `markedBeepsInfinitelyManyTimesForm M qMark symMark`. -/
theorem marked_padded_worm_pa_independent_infinitely_many_times
    {M : Spec.Machine} {qMark : Nat} {symMark : Bool}
    (sim : Worm.SimulatesMarkedPaddedWorm M qMark symMark) :
    ¬ Spec.PA.Derives (markedBeepsInfinitelyManyTimesForm M qMark symMark) ∧
    ¬ Spec.PA.Derives (.neg (markedBeepsInfinitelyManyTimesForm M qMark symMark)) :=
  ⟨marked_padded_worm_pa_not_derives_infinitely_many_times sim,
   marked_padded_worm_pa_not_derives_neg_infinitely_many_times sim⟩

/-- State-visit companion corollary: PA cannot prove `notEventuallySilentForm M qBeep`
    nor its negation for any `Worm.SimulatesPaddedWorm M qBeep`. -/
theorem padded_worm_pa_not_derives_notEventuallySilent
    {M : Spec.Machine} {qBeep : Nat} (sim : Worm.SimulatesPaddedWorm M qBeep) :
    ¬ Spec.PA.Derives (notEventuallySilentForm M qBeep) :=
  fun hDer => padded_worm_pa_not_derives_infinitely_often sim
    (pa_derives_infinitely_often_of_notEventuallySilent hDer)

theorem padded_worm_pa_independent_notEventuallySilent
    {M : Spec.Machine} {qBeep : Nat} (sim : Worm.SimulatesPaddedWorm M qBeep) :
    ¬ Spec.PA.Derives (notEventuallySilentForm M qBeep) ∧
    ¬ Spec.PA.Derives (.neg (notEventuallySilentForm M qBeep)) :=
  ⟨padded_worm_pa_not_derives_notEventuallySilent sim,
   fun hder => pa_sound hder PAControls.env0
     ((notEventuallySilentForm_exact M qBeep).mpr sim.beepsInfinitelyOften PAControls.env0)⟩

/-! ## 8. Axiom Audit -/

#print axioms markedBeepsInfinitelyOften_iff_manyTimes
#print axioms markedNotEventuallySilent_imp_infinitelyOften
#print axioms markedInfinitelyOften_imp_notEventuallySilent
#print axioms pa_derives_marked_infinitely_often_of_notEventuallySilent
#print axioms pa_derives_markedNotEventuallySilent_iff
#print axioms notEventuallySilent_imp_infinitelyOften
#print axioms pa_derives_infinitely_often_of_notEventuallySilent
#print axioms pa_derives_notEventuallySilent_iff
#print axioms markedBeepAtForm_exact
#print axioms markedBeepAtNumeralForm_exact
#print axioms markedBeepsInfinitelyOftenForm_exact
#print axioms markedNotEventuallySilentForm_exact
#print axioms notEventuallySilentForm_exact
#print axioms markedSeenByForm_exact
#print axioms markedBeepsInfinitelyManyTimesForm_exact
#print axioms pa_derives_finite_marked_beep
#print axioms pa_derives_trivial_marked_beeper
#print axioms pa_not_derives_neg_marked_infinitely_often
#print axioms pa_not_derives_neg_markedNotEventuallySilent
#print axioms pa_not_derives_neg_marked_infinitely_many_times
#print axioms markedSeenByForm_is_sigma1
#print axioms markedBeepsInfinitelyOftenBody_is_sigma1
#print axioms pa_unprovable_marked_infinitely_often
#print axioms pa_unprovable_marked_infinitely_many_times
#print axioms Worm.SimulatesMarkedPaddedWorm.beepsInfinitelyOften
#print axioms Worm.SimulatesMarkedPaddedWorm.beepsInfinitelyManyTimes
#print axioms Worm.SimulatesMarkedPaddedWorm.exists_super_F_quiet_battle
#print axioms Worm.SimulatesMarkedPaddedWorm.quiet_window
#print axioms Worm.SimulatesMarkedPaddedWorm.count_growth
#print axioms marked_padded_worm_beeps_infinitely_often
#print axioms marked_padded_worm_beeps_infinitely_many_times
#print axioms marked_padded_worm_infinitely_often_sentence_true
#print axioms marked_padded_worm_notEventuallySilent_sentence_true
#print axioms marked_padded_worm_infinitely_many_times_sentence_true
#print axioms marked_padded_worm_pa_not_derives_infinitely_often
#print axioms marked_padded_worm_pa_not_derives_notEventuallySilent
#print axioms marked_padded_worm_pa_not_derives_infinitely_many_times
#print axioms marked_padded_worm_pa_not_derives_neg_infinitely_often
#print axioms marked_padded_worm_pa_not_derives_neg_notEventuallySilent
#print axioms marked_padded_worm_pa_not_derives_neg_infinitely_many_times
#print axioms marked_padded_worm_pa_independent_infinitely_often
#print axioms marked_padded_worm_pa_independent_notEventuallySilent
#print axioms marked_padded_worm_pa_independent_infinitely_many_times
#print axioms padded_worm_pa_not_derives_notEventuallySilent
#print axioms padded_worm_pa_independent_notEventuallySilent

end BeeperPA
