import BeeperPA.CutElim.Bounding

/-!
# Gentzen–Schütte–Buchholz `< ε₀` Ordinal Analysis & `Π⁰₂` Bounding for PA

Public interface (`namespace BeeperPA`, `import Init` only) exposing:
1. Unconditional `< ε₀` Fast-Growing Hierarchy (`Ordinal.E0.F`) witness bounds for any
   `Spec.PA.Derives (.all 0 (.ex 1 body))` with `Sigma1Form body`.
2. Concrete `Π⁰₂` bounding theorems for `Spec.beepsInfinitelyManyTimesForm` and
   `Spec.beepsInfinitelyOftenForm` on arbitrary binary Turing machines `M : Spec.Machine`.
3. Machine-agnostic PA-unprovability criteria (`¬ Spec.PA.Derives ...`) from `F_α` growth
   domination / desert gaps, ready for `EngineMain.lean`.

Note on `n = 0`: In Buchholz–Wainer's definition (`Ordinal.lean`), `Ordinal.E0.F α 0 = 1`
for every `α < ε₀` (`e0_F_zero_eq_one`), whereas for all `x ≥ 1` (`max n 1` or `n + 1`),
`F α x` grows past every PA-provably total recursive function as `α → ε₀`. We export both
uniform `max n 1` / `n + 1` bounds for all `n : Nat` and exact `F α n` bounds for all `1 ≤ n`.
-/

set_option autoImplicit false

namespace BeeperPA

open BeeperPA.Spec
open BeeperPA.Spec.PA
open BeeperPA.Spec.TraceEncoding
open BeeperPA.Ordinal

/-- Re-export of the syntactic `Σ⁰₁` fragment of `Spec.PA.Form`. -/
abbrev Sigma1Form : Form → Prop := CutElim.Sigma1Form

/-- In Buchholz–Wainer's Fast-Growing Hierarchy (`Ordinal.lean`), `F α 0 = 1` for all `α < ε₀`. -/
theorem e0_F_zero_eq_one (α : E0) : E0.F α 0 = 1 :=
  CutElim.F_zero_eq_one α

/-- Monotonicity of `Ordinal.E0.F α` in its natural-number argument. -/
theorem e0_F_mono_right {α : E0} {x y : Nat} (h : x ≤ y) : E0.F α x ≤ E0.F α y :=
  CutElim.F_mono_right h

/-! ## 1. Free-Variable Scoping for `beepAtForm` and `seenByForm` -/

private def FreeIn (S : List Nat) (p : Form) : Prop :=
  ∀ v ∈ p.freeVars, v ∈ S

private def TermVarsIn (S : List Nat) (t : Term) : Prop :=
  ∀ v ∈ t.vars, v ∈ S

private theorem freeIn_eq {S : List Nat} {t u : Term}
    (ht : TermVarsIn S t) (hu : TermVarsIn S u) : FreeIn S (.eq t u) := by
  intro v hv
  rcases List.mem_append.mp hv with h1 | h2
  · exact ht v h1
  · exact hu v h2

private theorem freeIn_lt {S : List Nat} {t u : Term}
    (ht : TermVarsIn S t) (hu : TermVarsIn S u) : FreeIn S (.lt t u) := by
  intro v hv
  rcases List.mem_append.mp hv with h1 | h2
  · exact ht v h1
  · exact hu v h2

private theorem freeIn_le {S : List Nat} {t u : Term}
    (ht : TermVarsIn S t) (hu : TermVarsIn S u) : FreeIn S (.le t u) :=
  freeIn_lt ht hu

private theorem freeIn_neg {S : List Nat} {p : Form} (hp : FreeIn S p) :
    FreeIn S (.neg p) := hp

private theorem freeIn_imp {S : List Nat} {p q : Form}
    (hp : FreeIn S p) (hq : FreeIn S q) : FreeIn S (.imp p q) := by
  intro v hv
  rcases List.mem_append.mp hv with h1 | h2
  · exact hp v h1
  · exact hq v h2

private theorem freeIn_or {S : List Nat} {p q : Form}
    (hp : FreeIn S p) (hq : FreeIn S q) : FreeIn S (.or p q) :=
  freeIn_imp (freeIn_neg hp) hq

private theorem freeIn_and {S : List Nat} {p q : Form}
    (hp : FreeIn S p) (hq : FreeIn S q) : FreeIn S (.and p q) :=
  freeIn_neg (freeIn_imp hp (freeIn_neg hq))

private theorem freeIn_all {S : List Nat} (x : Nat) {p : Form}
    (hp : FreeIn (x :: S) p) : FreeIn S (.all x p) := by
  intro v hv
  simp only [Form.freeVars, List.mem_filter, bne_iff_ne] at hv
  rcases List.mem_cons.mp (hp v hv.1) with rfl | hm
  · exact absurd rfl hv.2
  · exact hm

private theorem freeIn_ex {S : List Nat} (x : Nat) {p : Form}
    (hp : FreeIn (x :: S) p) : FreeIn S (.ex x p) :=
  freeIn_neg (freeIn_all x (freeIn_neg hp))

private theorem freeIn_bEx {S : List Nat} (x : Nat) {bound : Term} {p : Form}
    (hb : TermVarsIn S bound) (hp : FreeIn (x :: S) p) :
    FreeIn S (.bEx x bound p) := by
  refine freeIn_ex x (freeIn_and (freeIn_lt ?_ ?_) hp)
  · intro v hv; simp [Term.vars] at hv; subst hv; exact List.mem_cons_self
  · intro v hv; exact List.mem_cons_of_mem _ (hb v hv)

private theorem freeIn_bAll {S : List Nat} (x : Nat) {bound : Term} {p : Form}
    (hb : TermVarsIn S bound) (hp : FreeIn (x :: S) p) :
    FreeIn S (.bAll x bound p) := by
  refine freeIn_all x (freeIn_imp (freeIn_lt ?_ ?_) hp)
  · intro v hv; simp [Term.vars] at hv; subst hv; exact List.mem_cons_self
  · intro v hv; exact List.mem_cons_of_mem _ (hb v hv)

private theorem freeIn_conjList {S : List Nat} : {fs : List Form} →
    (∀ f ∈ fs, FreeIn S f) → FreeIn S (conjList fs)
  | [], _ => fun _ hv => nomatch hv
  | [f], hf => hf f (List.mem_singleton_self f)
  | f :: _ :: _, hf =>
    freeIn_and (hf f List.mem_cons_self)
      (freeIn_conjList (fun h hh => hf h (List.mem_cons_of_mem _ hh)))

private theorem freeIn_disjList {S : List Nat} : {fs : List Form} →
    (∀ f ∈ fs, FreeIn S f) → FreeIn S (disjList fs)
  | [], _ => fun _ hv => nomatch hv
  | [f], hf => hf f (List.mem_singleton_self f)
  | f :: _ :: _, hf =>
    freeIn_or (hf f List.mem_cons_self)
      (freeIn_disjList (fun h hh => hf h (List.mem_cons_of_mem _ hh)))

private theorem termVarsIn_num (S : List Nat) : (n : Nat) → TermVarsIn S (.num n)
  | 0     => fun _ hv => nomatch hv
  | n + 1 => termVarsIn_num S n

private theorem termVarsIn_var {S : List Nat} {x : Nat} (hx : x ∈ S) :
    TermVarsIn S (.var x) := by
  intro v hv; simp [Term.vars] at hv; subst hv; exact hx

private theorem termVarsIn_add {S : List Nat} {t u : Term}
    (ht : TermVarsIn S t) (hu : TermVarsIn S u) : TermVarsIn S (.add t u) := by
  intro v hv
  rcases List.mem_append.mp hv with h1 | h2
  · exact ht v h1
  · exact hu v h2

private theorem termVarsIn_mul {S : List Nat} {t u : Term}
    (ht : TermVarsIn S t) (hu : TermVarsIn S u) : TermVarsIn S (.mul t u) := by
  intro v hv
  rcases List.mem_append.mp hv with h1 | h2
  · exact ht v h1
  · exact hu v h2

private theorem freeIn_betaForm {S : List Nat} {b c idx val : Term}
    (hb : TermVarsIn S b) (hc : TermVarsIn S c)
    (hi : TermVarsIn S idx) (hv : TermVarsIn S val) :
    FreeIn S (betaForm b c idx val) := by
  unfold betaForm
  have hmod : TermVarsIn S (.add (.num 1) (.mul (.add idx (.num 1)) c)) :=
    termVarsIn_add (termVarsIn_num S 1)
      (termVarsIn_mul (termVarsIn_add hi (termVarsIn_num S 1)) hc)
  refine freeIn_and (freeIn_lt hv hmod) (freeIn_bEx 11 hb ?_)
  have liftS : ∀ {t : Term}, TermVarsIn S t → TermVarsIn (11 :: S) t :=
    fun ht w hw => List.mem_cons_of_mem _ (ht w hw)
  exact freeIn_eq (liftS hb)
    (termVarsIn_add (termVarsIn_mul (termVarsIn_var (List.mem_cons_self)) (liftS hmod))
      (liftS hv))

private theorem freeIn_stepForm3 {S : List Nat}
    (h12 : 12 ∈ S) (h13 : 13 ∈ S) (h14 : 14 ∈ S)
    (h16 : 16 ∈ S) (h17 : 17 ∈ S) (h18 : 18 ∈ S)
    (M : Machine) : FreeIn S (stepForm3 M) := by
  unfold stepForm3
  let S4 := 23 :: 22 :: 21 :: 20 :: S
  have memS4 : ∀ {x : Nat}, x ∈ S → x ∈ S4 := fun h =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))
  have hv12 : TermVarsIn S4 (.var 12) := termVarsIn_var (memS4 h12)
  have hv13 : TermVarsIn S4 (.var 13) := termVarsIn_var (memS4 h13)
  have hv14 : TermVarsIn S4 (.var 14) := termVarsIn_var (memS4 h14)
  have hv16 : TermVarsIn S4 (.var 16) := termVarsIn_var (memS4 h16)
  have hv17 : TermVarsIn S4 (.var 17) := termVarsIn_var (memS4 h17)
  have hv18 : TermVarsIn S4 (.var 18) := termVarsIn_var (memS4 h18)
  have hv20 : TermVarsIn S4 (.var 20) := termVarsIn_var (by simp [S4])
  have hv21 : TermVarsIn S4 (.var 21) := termVarsIn_var (by simp [S4])
  have hv22 : TermVarsIn S4 (.var 22) := termVarsIn_var (by simp [S4])
  have hv23 : TermVarsIn S4 (.var 23) := termVarsIn_var (by simp [S4])
  refine freeIn_bEx 20 (termVarsIn_var h13) <|
    freeIn_bEx 21 (termVarsIn_var (List.mem_cons_of_mem _ h14)) <|
    freeIn_bEx 22 (termVarsIn_num _ 2) <|
    freeIn_bEx 23 (termVarsIn_num _ 2) ?_
  apply freeIn_conjList
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact freeIn_eq hv13 (termVarsIn_add (termVarsIn_mul (termVarsIn_num S4 2) hv20) hv22)
  · exact freeIn_eq hv14 (termVarsIn_add (termVarsIn_mul (termVarsIn_num S4 2) hv21) hv23)
  · apply freeIn_disjList
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hg1
    · apply freeIn_conjList
      intro h hh
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl | rfl | rfl
      · exact freeIn_eq hv12 (termVarsIn_num S4 0)
      · exact freeIn_eq hv16 (termVarsIn_num S4 0)
      · exact freeIn_eq hv17 hv13
      · exact freeIn_eq hv18 hv14
    · rcases List.mem_cons.mp hg1 with rfl | hg2
      · apply freeIn_conjList
        intro h hh
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
        rcases hh with rfl | rfl | rfl | rfl
        · exact freeIn_le (termVarsIn_num S4 _) hv12
        · exact freeIn_eq hv16 (termVarsIn_num S4 0)
        · exact freeIn_eq hv17 hv13
        · exact freeIn_eq hv18 hv14
      · -- Arms from tableArms:
        suffices ∀ (q : Nat) (tbl : Table), ∀ arm ∈ tableArms q tbl, FreeIn S4 arm from
          this 0 M.table g hg2
        intro q tbl
        induction tbl generalizing q with
        | nil => intro _ h; exact nomatch h
        | cons row rest ih =>
          rcases row with ⟨tr0, tr1⟩
          intro arm harm
          have checkArm : ∀ (q0 : Nat) (rb : Bool) (tr : Trans),
              FreeIn S4 (transArmForm q0 rb tr) := by
            intro q0 rb tr
            unfold transArmForm
            apply freeIn_conjList
            intro h hh
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
            rcases hh with rfl | rfl | rfl | rfl
            · exact freeIn_eq hv12 (termVarsIn_num S4 _)
            · exact freeIn_eq hv23 (termVarsIn_num S4 _)
            · exact freeIn_eq hv16 (termVarsIn_num S4 _)
            · cases tr.dir
              · exact freeIn_and
                  (freeIn_eq hv17 hv20)
                  (freeIn_eq hv18 (termVarsIn_add
                    (termVarsIn_mul (termVarsIn_num S4 2)
                      (termVarsIn_add (termVarsIn_mul (termVarsIn_num S4 2) hv21)
                        (termVarsIn_num S4 _))) hv22))
              · exact freeIn_and
                  (freeIn_eq hv17 (termVarsIn_add
                    (termVarsIn_mul (termVarsIn_num S4 2) hv13) (termVarsIn_num S4 _)))
                  (freeIn_eq hv18 hv21)
          rcases List.mem_cons.mp harm with rfl | ha1
          · exact checkArm q false tr0
          · rcases List.mem_cons.mp ha1 with rfl | ha2
            · exact checkArm q true tr1
            · exact ih (q + 1) arm ha2

private theorem freeVars_beepAtForm_var1 (M : Machine) (qBeep : Nat) :
    ∀ v ∈ (beepAtForm M qBeep (.var 1)).freeVars, v = 1 := by
  suffices FreeIn [1] (beepAtForm M qBeep (.var 1)) by
    intro v hv
    simpa using this v hv
  unfold beepAtForm
  refine freeIn_ex 2 <| freeIn_ex 3 <| freeIn_ex 4 <|
    freeIn_ex 5 <| freeIn_ex 6 <| freeIn_ex 7 ?_
  let S0 : List Nat := [7, 6, 5, 4, 3, 2, 1]
  have ht1 : TermVarsIn S0 (.succ (.var 1)) := termVarsIn_var (by decide)
  have hcs : TermVarsIn S0 (.var 3) := termVarsIn_var (by decide)
  have hcl : TermVarsIn S0 (.var 5) := termVarsIn_var (by decide)
  have hcr : TermVarsIn S0 (.var 7) := termVarsIn_var (by decide)
  have hrow : TermVarsIn S0
      (Term.add (.num (M.table.length + 2))
        (.add (.num 1) (.mul (.succ (.succ (.var 1)))
          (.add (.num 1) (.add (.var 3) (.add (.var 5) (.var 7))))))) :=
    termVarsIn_add (termVarsIn_num S0 _)
      (termVarsIn_add (termVarsIn_num S0 1)
        (termVarsIn_mul ht1
          (termVarsIn_add (termVarsIn_num S0 1)
            (termVarsIn_add hcs (termVarsIn_add hcl hcr)))))
  apply freeIn_conjList
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl
  · apply freeIn_conjList
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact freeIn_betaForm (termVarsIn_var (by decide)) hcs (termVarsIn_num S0 0) (termVarsIn_num S0 _)
    · exact freeIn_betaForm (termVarsIn_var (by decide)) hcl (termVarsIn_num S0 0) (termVarsIn_num S0 0)
    · exact freeIn_betaForm (termVarsIn_var (by decide)) hcr (termVarsIn_num S0 0) (termVarsIn_num S0 0)
  · refine freeIn_bAll 10 ht1 ?_
    have liftR : ∀ {L : List Nat}, (∀ x ∈ S0, x ∈ L) →
        TermVarsIn L (Term.add (.num (M.table.length + 2))
          (.add (.num 1) (.mul (.succ (.succ (.var 1)))
            (.add (.num 1) (.add (.var 3) (.add (.var 5) (.var 7))))))) :=
      fun hsub v hv => hsub v (hrow v hv)
    refine freeIn_bEx 12 (liftR (by decide)) <|
      freeIn_bEx 13 (liftR (by decide)) <|
      freeIn_bEx 14 (liftR (by decide)) <|
      freeIn_bEx 16 (liftR (by decide)) <|
      freeIn_bEx 17 (liftR (by decide)) <|
      freeIn_bEx 18 (liftR (by decide)) ?_
    let S1 : List Nat := [18, 17, 16, 14, 13, 12, 10, 7, 6, 5, 4, 3, 2, 1]
    apply freeIn_conjList
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl
    · apply freeIn_conjList
      intro h hh
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl | rfl <;>
        exact freeIn_betaForm (termVarsIn_var (by decide)) (termVarsIn_var (by decide))
          (termVarsIn_var (by decide)) (termVarsIn_var (by decide))
    · apply freeIn_conjList
      intro h hh
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl | rfl <;>
        exact freeIn_betaForm (termVarsIn_var (by decide)) (termVarsIn_var (by decide))
          (termVarsIn_var (by decide)) (termVarsIn_var (by decide))
    · exact freeIn_stepForm3 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) M
  · exact freeIn_betaForm (termVarsIn_var (by decide)) hcs ht1 (termVarsIn_num S0 _)

private theorem freeVars_seenByForm_var01 (M : Machine) (qBeep : Nat) :
    ∀ v ∈ (seenByForm M qBeep (.var 0) (.var 1)).freeVars, v = 0 ∨ v = 1 := by
  suffices FreeIn [0, 1] (seenByForm M qBeep (.var 0) (.var 1)) by
    intro v hv
    simpa using this v hv
  unfold seenByForm
  refine freeIn_ex 2 <| freeIn_ex 3 <| freeIn_ex 4 <| freeIn_ex 5 <|
    freeIn_ex 6 <| freeIn_ex 7 <| freeIn_ex 8 <| freeIn_ex 9 ?_
  let S0 : List Nat := [9, 8, 7, 6, 5, 4, 3, 2, 0, 1]
  have ht1 : TermVarsIn S0 (.var 1) := termVarsIn_var (by decide)
  have hrow : TermVarsIn S0
      (Term.add (.num (M.table.length + 2))
        (.add (.num 1) (.mul (.succ (.var 1))
          (.add (.num 1) (.add (.var 3) (.add (.var 5) (.add (.var 7) (.var 9)))))))) :=
    termVarsIn_add (termVarsIn_num S0 _)
      (termVarsIn_add (termVarsIn_num S0 1)
        (termVarsIn_mul ht1
          (termVarsIn_add (termVarsIn_num S0 1)
            (termVarsIn_add (termVarsIn_var (by decide))
              (termVarsIn_add (termVarsIn_var (by decide))
                (termVarsIn_add (termVarsIn_var (by decide))
                  (termVarsIn_var (by decide))))))))
  have liftR : ∀ {L : List Nat}, (∀ x ∈ S0, x ∈ L) →
      TermVarsIn L (Term.add (.num (M.table.length + 2))
        (.add (.num 1) (.mul (.succ (.var 1))
          (.add (.num 1) (.add (.var 3) (.add (.var 5) (.add (.var 7) (.var 9)))))))) :=
    fun hsub v hv => hsub v (hrow v hv)
  apply freeIn_conjList
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl
  · apply freeIn_conjList
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact freeIn_betaForm (termVarsIn_var (by decide)) (termVarsIn_var (by decide))
        (termVarsIn_num S0 0) (termVarsIn_num S0 _)
    · exact freeIn_betaForm (termVarsIn_var (by decide)) (termVarsIn_var (by decide))
        (termVarsIn_num S0 0) (termVarsIn_num S0 0)
    · exact freeIn_betaForm (termVarsIn_var (by decide)) (termVarsIn_var (by decide))
        (termVarsIn_num S0 0) (termVarsIn_num S0 0)
    · exact freeIn_betaForm (termVarsIn_var (by decide)) (termVarsIn_var (by decide))
        (termVarsIn_num S0 0) (termVarsIn_num S0 0)
  · refine freeIn_bAll 10 ht1 ?_
    refine freeIn_bEx 12 (liftR (by decide)) <|
      freeIn_bEx 13 (liftR (by decide)) <|
      freeIn_bEx 14 (liftR (by decide)) <|
      freeIn_bEx 15 (liftR (by decide)) <|
      freeIn_bEx 16 (liftR (by decide)) <|
      freeIn_bEx 17 (liftR (by decide)) <|
      freeIn_bEx 18 (liftR (by decide)) <|
      freeIn_bEx 19 (liftR (by decide)) ?_
    let S1 : List Nat := [19, 18, 17, 16, 15, 14, 13, 12, 10, 9, 8, 7, 6, 5, 4, 3, 2, 0, 1]
    apply freeIn_conjList
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · apply freeIn_conjList
      intro h hh
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl | rfl | rfl <;>
        exact freeIn_betaForm (termVarsIn_var (by decide)) (termVarsIn_var (by decide))
          (termVarsIn_var (by decide)) (termVarsIn_var (by decide))
    · apply freeIn_conjList
      intro h hh
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl | rfl | rfl <;>
        exact freeIn_betaForm (termVarsIn_var (by decide)) (termVarsIn_var (by decide))
          (termVarsIn_var (by decide)) (termVarsIn_var (by decide))
    · exact freeIn_stepForm3 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) M
    · unfold countStepForm
      apply freeIn_disjList
      intro h hh
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl | rfl
      · exact freeIn_and (freeIn_eq (termVarsIn_var (by decide)) (termVarsIn_num S1 _))
          (freeIn_eq (termVarsIn_var (by decide)) (termVarsIn_var (by decide)))
      · exact freeIn_and (freeIn_lt (termVarsIn_var (by decide)) (termVarsIn_num S1 _))
          (freeIn_eq (termVarsIn_var (by decide)) (termVarsIn_var (by decide)))
      · exact freeIn_and (freeIn_lt (termVarsIn_num S1 _) (termVarsIn_var (by decide)))
          (freeIn_eq (termVarsIn_var (by decide)) (termVarsIn_var (by decide)))
  · refine freeIn_bEx 12 (liftR (by decide)) <|
      freeIn_bEx 13 (liftR (by decide)) <|
      freeIn_bEx 14 (liftR (by decide)) <|
      freeIn_bEx 15 (liftR (by decide)) ?_
    refine freeIn_and ?_ (freeIn_lt (termVarsIn_var (by decide)) (termVarsIn_var (by decide)))
    apply freeIn_conjList
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;>
      exact freeIn_betaForm (termVarsIn_var (by decide)) (termVarsIn_var (by decide))
        (termVarsIn_var (by decide)) (termVarsIn_var (by decide))

/-! ## 2. General `Π⁰₂` Bounding Theorems (`< ε₀`) -/

/-- General `Π⁰₂` bounding theorem for any `body` in `Sigma1Form` with free variables in `{0, 1}`. -/
theorem pa_derives_pi02_bounded
    {body : Form}
    (hSigma1 : Sigma1Form body)
    (hFree : ∀ v ∈ body.freeVars, v = 0 ∨ v = 1)
    (hDer : Derives (.all 0 (.ex 1 body))) :
    ∃ α : E0, ∀ n : Nat, ∃ t : Nat,
      t ≤ E0.F α (max n 1) ∧
      ∀ env : Env, env 0 = n → env 1 = t → body.holds env :=
  CutElim.pa_derives_pi02_bounded hSigma1 hFree hDer

/-- Exact `E0.F α n` corollary for all `n ≥ 1`. -/
theorem pa_derives_pi02_bounded_pos
    {body : Form}
    (hSigma1 : Sigma1Form body)
    (hFree : ∀ v ∈ body.freeVars, v = 0 ∨ v = 1)
    (hDer : Derives (.all 0 (.ex 1 body))) :
    ∃ α : E0, ∀ n : Nat, 1 ≤ n → ∃ t : Nat,
      t ≤ E0.F α n ∧
      ∀ env : Env, env 0 = n → env 1 = t → body.holds env := by
  obtain ⟨α, hα⟩ := pa_derives_pi02_bounded hSigma1 hFree hDer
  refine ⟨α, fun n hn => ?_⟩
  obtain ⟨t, ht, hholds⟩ := hα n
  rw [Nat.max_eq_left hn] at ht
  exact ⟨t, ht, hholds⟩

/-- Shifted `E0.F α (n + 1)` corollary for all `n : Nat` (including `n = 0`). -/
theorem pa_derives_pi02_bounded_succ
    {body : Form}
    (hSigma1 : Sigma1Form body)
    (hFree : ∀ v ∈ body.freeVars, v = 0 ∨ v = 1)
    (hDer : Derives (.all 0 (.ex 1 body))) :
    ∃ α : E0, ∀ n : Nat, ∃ t : Nat,
      t ≤ E0.F α (n + 1) ∧
      ∀ env : Env, env 0 = n → env 1 = t → body.holds env := by
  obtain ⟨α, hα⟩ := pa_derives_pi02_bounded hSigma1 hFree hDer
  refine ⟨α, fun n => ?_⟩
  obtain ⟨t, ht, hholds⟩ := hα n
  have hle : max n 1 ≤ n + 1 := by omega
  exact ⟨t, Nat.le_trans ht (e0_F_mono_right hle), hholds⟩

/-! ## 3. Concrete Bounding Theorems for Beeping Turing Machines -/

theorem seenByForm_is_sigma1 (M : Machine) (qBeep : Nat) :
    Sigma1Form (seenByForm M qBeep (.var 0) (.var 1)) :=
  CutElim.sigma1_seenByForm M qBeep (.var 0) (.var 1) (by simp [Term.vars])

theorem beepsInfinitelyOftenBody_is_sigma1 (M : Machine) (qBeep : Nat) :
    Sigma1Form (.and (.le (.var 0) (.var 1)) (beepAtForm M qBeep (.var 1))) :=
  .and (.le _ _) (CutElim.sigma1_beepAtForm M qBeep (.var 1) (by simp [Term.vars]))

/-- Unconditional `< ε₀` witness bound when `PA` derives `beepsInfinitelyManyTimesForm M qBeep`. -/
theorem pa_derives_infinitely_many_times_bounded
    (M : Machine) (qBeep : Nat)
    (hDer : Derives (beepsInfinitelyManyTimesForm M qBeep)) :
    ∃ α : E0, ∀ n : Nat, ∃ t : Nat,
      t ≤ E0.F α (max n 1) ∧
      ∀ env : Env, env 0 = n → env 1 = t →
        (seenByForm M qBeep (.var 0) (.var 1)).holds env :=
  pa_derives_pi02_bounded
    (seenByForm_is_sigma1 M qBeep)
    (freeVars_seenByForm_var01 M qBeep)
    hDer

/-- Exact `E0.F α n` version of `pa_derives_infinitely_many_times_bounded` for all `n ≥ 1`. -/
theorem pa_derives_infinitely_many_times_bounded_pos
    (M : Machine) (qBeep : Nat)
    (hDer : Derives (beepsInfinitelyManyTimesForm M qBeep)) :
    ∃ α : E0, ∀ n : Nat, 1 ≤ n → ∃ t : Nat,
      t ≤ E0.F α n ∧
      ∀ env : Env, env 0 = n → env 1 = t →
        (seenByForm M qBeep (.var 0) (.var 1)).holds env :=
  pa_derives_pi02_bounded_pos
    (seenByForm_is_sigma1 M qBeep)
    (freeVars_seenByForm_var01 M qBeep)
    hDer

/-- `E0.F α (n + 1)` version of `pa_derives_infinitely_many_times_bounded` for all `n : Nat`. -/
theorem pa_derives_infinitely_many_times_bounded_succ
    (M : Machine) (qBeep : Nat)
    (hDer : Derives (beepsInfinitelyManyTimesForm M qBeep)) :
    ∃ α : E0, ∀ n : Nat, ∃ t : Nat,
      t ≤ E0.F α (n + 1) ∧
      ∀ env : Env, env 0 = n → env 1 = t →
        (seenByForm M qBeep (.var 0) (.var 1)).holds env :=
  pa_derives_pi02_bounded_succ
    (seenByForm_is_sigma1 M qBeep)
    (freeVars_seenByForm_var01 M qBeep)
    hDer

/-- Unconditional `< ε₀` witness bound when `PA` derives `beepsInfinitelyOftenForm M qBeep`. -/
theorem pa_derives_infinitely_often_bounded
    (M : Machine) (qBeep : Nat)
    (hDer : Derives (beepsInfinitelyOftenForm M qBeep)) :
    ∃ α : E0, ∀ N : Nat, ∃ t : Nat,
      N ≤ t ∧ t ≤ E0.F α (max N 1) ∧
      ∀ env : Env, env 1 = t →
        (beepAtForm M qBeep (.var 1)).holds env := by
  have hFree : ∀ v ∈ (Form.and (.le (.var 0) (.var 1))
      (beepAtForm M qBeep (.var 1))).freeVars, v = 0 ∨ v = 1 := by
    intro v hv
    simp only [Form.and, Form.le, Form.freeVars, List.mem_append, Term.vars] at hv
    rcases hv with hle | hb
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hle
      exact hle
    · exact .inr (freeVars_beepAtForm_var1 M qBeep v hb)
  obtain ⟨α, hα⟩ := pa_derives_pi02_bounded
    (beepsInfinitelyOftenBody_is_sigma1 M qBeep) hFree hDer
  refine ⟨α, fun N => ?_⟩
  obtain ⟨t, ht_le, hholds⟩ := hα N
  let env0 : Env := (Env.update (fun _ => 0) 0 N).update 1 t
  have h01 := hholds env0 (by simp [env0, Env.update]) (by simp [env0, Env.update])
  have hAnd : (Form.le (.var 0) (.var 1)).holds env0 ∧
      (beepAtForm M qBeep (.var 1)).holds env0 := by
    rw [← CutElim.translate_holds] at h01
    rw [CutElim.translate_and] at h01
    exact ⟨(CutElim.translate_holds _ env0).mp h01.1,
           (CutElim.translate_holds _ env0).mp h01.2⟩
  have hN_le_t : N ≤ t := by
    have hlt : env0 0 < env0 1 + 1 := hAnd.1
    simp [env0, Env.update] at hlt
    omega
  refine ⟨t, hN_le_t, ht_le, fun env he1 => ?_⟩
  refine (CutElim.form_holds_congr (beepAtForm M qBeep (.var 1)) ?_).mp hAnd.2
  intro v hv
  have hv1 := freeVars_beepAtForm_var1 M qBeep v hv
  subst hv1
  simp [env0, Env.update, he1]

/-- Exact `E0.F α N` version of `pa_derives_infinitely_often_bounded` for all `N ≥ 1`. -/
theorem pa_derives_infinitely_often_bounded_pos
    (M : Machine) (qBeep : Nat)
    (hDer : Derives (beepsInfinitelyOftenForm M qBeep)) :
    ∃ α : E0, ∀ N : Nat, 1 ≤ N → ∃ t : Nat,
      N ≤ t ∧ t ≤ E0.F α N ∧
      ∀ env : Env, env 1 = t →
        (beepAtForm M qBeep (.var 1)).holds env := by
  obtain ⟨α, hα⟩ := pa_derives_infinitely_often_bounded M qBeep hDer
  refine ⟨α, fun N hN => ?_⟩
  obtain ⟨t, hNt, ht, hholds⟩ := hα N
  rw [Nat.max_eq_left hN] at ht
  exact ⟨t, hNt, ht, hholds⟩

/-- `E0.F α (N + 1)` version of `pa_derives_infinitely_often_bounded` for all `N : Nat`. -/
theorem pa_derives_infinitely_often_bounded_succ
    (M : Machine) (qBeep : Nat)
    (hDer : Derives (beepsInfinitelyOftenForm M qBeep)) :
    ∃ α : E0, ∀ N : Nat, ∃ t : Nat,
      N ≤ t ∧ t ≤ E0.F α (N + 1) ∧
      ∀ env : Env, env 1 = t →
        (beepAtForm M qBeep (.var 1)).holds env := by
  obtain ⟨α, hα⟩ := pa_derives_infinitely_often_bounded M qBeep hDer
  refine ⟨α, fun N => ?_⟩
  obtain ⟨t, hNt, ht, hholds⟩ := hα N
  have hle : max N 1 ≤ N + 1 := by omega
  exact ⟨t, hNt, Nat.le_trans ht (e0_F_mono_right hle), hholds⟩

/-! ## 4. Soundness, Consistency, and Machine-Agnostic Unprovability Corollaries -/

theorem pa_sound_inf {p : Form} (hDer : Derives p) : SentenceTrue p :=
  CutElim.pa_sound hDer

theorem pa_consistent_inf : ¬ Derives Form.bot := by
  intro hDer
  have h := pa_sound_inf hDer (fun _ => 0)
  exact h rfl

theorem beepCount_mono (M : Machine) (qBeep : Nat) {t1 t2 : Nat} (h : t1 ≤ t2) :
    beepCount M qBeep t1 ≤ beepCount M qBeep t2 := by
  induction t2 with
  | zero =>
    have ht0 : t1 = 0 := by omega
    rw [ht0]; exact Nat.le_refl _
  | succ t2' ih =>
    by_cases heq : t1 = t2' + 1
    · rw [heq]; exact Nat.le_refl _
    · have hprev := ih (by omega)
      simp only [beepCount]
      omega

/-- High-level PA-unprovability criterion for `beepsInfinitelyManyTimesForm`:
    if `seenByForm` is semantically sound for `beepCount` and for every `α < ε₀` there is
    `n ≥ 1` where `beepCount M qBeep (E0.F α n) ≤ n`, then `PA` cannot prove
    `beepsInfinitelyManyTimesForm M qBeep`. -/
theorem pa_unprovable_infinitely_many_times
    (M : Machine) (qBeep : Nat)
    (hSeenSound : ∀ (n t : Nat) (env : Env),
      env 0 = n → env 1 = t →
      (seenByForm M qBeep (.var 0) (.var 1)).holds env →
      n < beepCount M qBeep t)
    (hGrowth : ∀ α : E0, ∃ n : Nat, 1 ≤ n ∧ beepCount M qBeep (E0.F α n) ≤ n) :
    ¬ Derives (beepsInfinitelyManyTimesForm M qBeep) := by
  intro hDer
  obtain ⟨α, hBound⟩ := pa_derives_infinitely_many_times_bounded_pos M qBeep hDer
  obtain ⟨n, hn1, hDom⟩ := hGrowth α
  obtain ⟨t, ht_le, hHolds⟩ := hBound n hn1
  let env0 : Env := (Env.update (fun _ => 0) 0 n).update 1 t
  have hlt : n < beepCount M qBeep t :=
    hSeenSound n t env0 (by simp [env0, Env.update]) (by simp [env0, Env.update])
      (hHolds env0 (by simp [env0, Env.update]) (by simp [env0, Env.update]))
  have hmono : beepCount M qBeep t ≤ beepCount M qBeep (E0.F α n) :=
    beepCount_mono M qBeep ht_le
  omega

/-- Variant of `pa_unprovable_infinitely_many_times` taking a lower bound `E0.F α n < t` on
    any time `t` reaching `n + 1` beeps. -/
theorem pa_unprovable_infinitely_many_times_of_time_lower_bound
    (M : Machine) (qBeep : Nat)
    (hSeenSound : ∀ (n t : Nat) (env : Env),
      env 0 = n → env 1 = t →
      (seenByForm M qBeep (.var 0) (.var 1)).holds env →
      n < beepCount M qBeep t)
    (hTimeLB : ∀ α : E0, ∃ n : Nat, 1 ≤ n ∧
      ∀ t : Nat, n < beepCount M qBeep t → E0.F α n < t) :
    ¬ Derives (beepsInfinitelyManyTimesForm M qBeep) := by
  refine pa_unprovable_infinitely_many_times M qBeep hSeenSound (fun α => ?_)
  obtain ⟨n, hn1, hLB⟩ := hTimeLB α
  refine ⟨n, hn1, ?_⟩
  by_cases hbad : n < beepCount M qBeep (E0.F α n)
  · exact absurd (hLB (E0.F α n) hbad) (Nat.lt_irrefl _)
  · omega

/-- High-level PA-unprovability criterion for `beepsInfinitelyOftenForm`:
    if `beepAtForm` is semantically sound for `BeepAt` and for every `α < ε₀` there is a
    desert `[N, E0.F α N]` (`1 ≤ N`) with no beeps, then `PA` cannot prove
    `beepsInfinitelyOftenForm M qBeep`. -/
theorem pa_unprovable_infinitely_often
    (M : Machine) (qBeep : Nat)
    (hBeepSound : ∀ (t : Nat) (env : Env),
      env 1 = t →
      (beepAtForm M qBeep (.var 1)).holds env →
      BeepAt M qBeep t)
    (hDesert : ∀ α : E0, ∃ N : Nat, 1 ≤ N ∧
      ∀ t : Nat, N ≤ t → t ≤ E0.F α N → ¬ BeepAt M qBeep t) :
    ¬ Derives (beepsInfinitelyOftenForm M qBeep) := by
  intro hDer
  obtain ⟨α, hBound⟩ := pa_derives_infinitely_often_bounded_pos M qBeep hDer
  obtain ⟨N, hN1, hNoBeep⟩ := hDesert α
  obtain ⟨t, hNt, ht_le, hHolds⟩ := hBound N hN1
  let env0 : Env := Env.update (fun _ => 0) 1 t
  have hBeep : BeepAt M qBeep t :=
    hBeepSound t env0 (by simp [env0, Env.update])
      (hHolds env0 (by simp [env0, Env.update]))
  exact hNoBeep t hNt ht_le hBeep

/-! ## 5. Axiom Audit -/

#print axioms e0_F_zero_eq_one
#print axioms e0_F_mono_right
#print axioms pa_derives_pi02_bounded
#print axioms pa_derives_pi02_bounded_pos
#print axioms pa_derives_pi02_bounded_succ
#print axioms seenByForm_is_sigma1
#print axioms beepsInfinitelyOftenBody_is_sigma1
#print axioms pa_derives_infinitely_many_times_bounded
#print axioms pa_derives_infinitely_many_times_bounded_pos
#print axioms pa_derives_infinitely_many_times_bounded_succ
#print axioms pa_derives_infinitely_often_bounded
#print axioms pa_derives_infinitely_often_bounded_pos
#print axioms pa_derives_infinitely_often_bounded_succ
#print axioms pa_sound_inf
#print axioms pa_consistent_inf
#print axioms beepCount_mono
#print axioms pa_unprovable_infinitely_many_times
#print axioms pa_unprovable_infinitely_many_times_of_time_lower_bound
#print axioms pa_unprovable_infinitely_often

end BeeperPA
