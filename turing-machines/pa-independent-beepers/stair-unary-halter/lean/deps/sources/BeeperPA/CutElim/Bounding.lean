import BeeperPA.CutElim.PAEmbed

/-!
# Cut-Free `Σ⁰₁` Witness Bounding & `Π⁰₂` Ordinal Analysis (`< ε₀`) for PA

Proves:
1. `infProof_sigma1_bounded`: Any cut-free derivation `InfProof α 0 k Γ` of `Sigma1Inf deg k`
   formulas witnesses at least one `X ∈ Γ` under `EvalBounded (F (liftOrd deg α) k) X`.
2. Syntactic `Sigma1Form : PA.Form → Prop` fragment, closed under bounded universal and
   unbounded existential quantification, containing `seenByForm` and `beepAtForm`.
3. General `Π⁰₂` Fast-Growing Hierarchy bounding theorems below `ε₀` for `PA.Derives`.
-/
set_option autoImplicit false

namespace BeeperPA.CutElim

open BeeperPA.Spec
open BeeperPA.Spec.PA
open BeeperPA.Spec.TraceEncoding
open BeeperPA.Ordinal
open BeeperPA.Ordinal.E0

/-! ## 1. Bounded Existential Evaluation (`EvalBounded`) on `InfForm` -/

def EvalBounded (M : Nat) : InfForm → Prop
  | .lit b   => b = true
  | .and A B => EvalBounded M A ∧ EvalBounded M B
  | .or  A B => EvalBounded M A ∨ EvalBounded M B
  | .all f   => ∀ n : Nat, EvalBounded M (f n)
  | .ex  f   => ∃ n : Nat, n ≤ M ∧ EvalBounded M (f n)

theorem EvalBounded_mono {M1 M2 : Nat} (hle : M1 ≤ M2) :
    {A : InfForm} → EvalBounded M1 A → EvalBounded M2 A
  | .lit _, h => h
  | .and _ _, ⟨h1, h2⟩ => ⟨EvalBounded_mono hle h1, EvalBounded_mono hle h2⟩
  | .or _ _, .inl h1 => .inl (EvalBounded_mono hle h1)
  | .or _ _, .inr h2 => .inr (EvalBounded_mono hle h2)
  | .all _, hf => fun n => EvalBounded_mono hle (hf n)
  | .ex _, ⟨n, hn, hfn⟩ => ⟨n, Nat.le_trans hn hle, EvalBounded_mono hle hfn⟩

theorem EvalBounded_holdsInf {M : Nat} :
    {A : InfForm} → EvalBounded M A → A.holdsInf
  | .lit _, h => h
  | .and _ _, ⟨h1, h2⟩ => ⟨EvalBounded_holdsInf h1, EvalBounded_holdsInf h2⟩
  | .or _ _, .inl h1 => .inl (EvalBounded_holdsInf h1)
  | .or _ _, .inr h2 => .inr (EvalBounded_holdsInf h2)
  | .all _, hf => fun n => EvalBounded_holdsInf (hf n)
  | .ex _, ⟨n, _, hfn⟩ => ⟨n, EvalBounded_holdsInf hfn⟩

/-! ## 2. Infinitary `Σ₁` Fragment (`Sigma1Inf`) and Cut-Free Bounding Lemma -/

inductive Sigma1Inf (deg : Nat) : Nat → InfForm → Prop
  | lit (k : Nat) (b : Bool) :
      Sigma1Inf deg k (.lit b)
  | and {k : Nat} {A B : InfForm} :
      Sigma1Inf deg k A → Sigma1Inf deg k B → Sigma1Inf deg k (.and A B)
  | or {k : Nat} {A B : InfForm} :
      Sigma1Inf deg k A → Sigma1Inf deg k B → Sigma1Inf deg k (.or A B)
  | ex {k : Nat} {f : Nat → InfForm} :
      (∀ m : Nat, Sigma1Inf deg (max k m) (f m)) →
      Sigma1Inf deg k (.ex f)
  | bAll {k V : Nat} {f : Nat → InfForm} :
      V ≤ iterStepParam deg k →
      (∀ n : Nat, n < V → Sigma1Inf deg (max k n) (f n)) →
      Sigma1Inf deg k (.all (fun n => .or (.lit (!decide (n < V))) (f n)))

theorem Sigma1Inf_mono {deg k1 k2 : Nat} (hle : k1 ≤ k2) {A : InfForm}
    (h : Sigma1Inf deg k1 A) : Sigma1Inf deg k2 A := by
  induction h generalizing k2 with
  | lit _ b => exact .lit k2 b
  | and _ _ ih1 ih2 => exact .and (ih1 hle) (ih2 hle)
  | or _ _ ih1 ih2 => exact .or (ih1 hle) (ih2 hle)
  | ex _ ihf =>
    refine .ex (fun m => ihf m ?_)
    exact Nat.max_le.mpr ⟨Nat.le_trans hle (Nat.le_max_left _ _), Nat.le_max_right _ _⟩
  | bAll hV _ ihf =>
    refine .bAll (Nat.le_trans hV (iterStepParam_mono deg hle)) (fun n hn => ihf n hn ?_)
    exact Nat.max_le.mpr ⟨Nat.le_trans hle (Nat.le_max_left _ _), Nat.le_max_right _ _⟩

private theorem inv_sigma1Inf_and {deg k : Nat} {A B : InfForm}
    (h : Sigma1Inf deg k (.and A B)) : Sigma1Inf deg k A ∧ Sigma1Inf deg k B := by
  cases h with
  | and hA hB => exact ⟨hA, hB⟩

private theorem inv_sigma1Inf_or {deg k : Nat} {A B : InfForm}
    (h : Sigma1Inf deg k (.or A B)) : Sigma1Inf deg k A ∧ Sigma1Inf deg k B := by
  cases h with
  | or hA hB => exact ⟨hA, hB⟩

private theorem inv_sigma1Inf_ex {deg k : Nat} {f : Nat → InfForm}
    (h : Sigma1Inf deg k (.ex f)) : ∀ m : Nat, Sigma1Inf deg (max k m) (f m) := by
  cases h with
  | ex hf => exact hf

private theorem inv_sigma1Inf_all {deg k : Nat} {g : Nat → InfForm}
    (h : Sigma1Inf deg k (.all g)) :
    ∃ (V : Nat) (f : Nat → InfForm),
      g = (fun n => .or (.lit (!decide (n < V))) (f n)) ∧
      V ≤ iterStepParam deg k ∧
      (∀ n : Nat, n < V → Sigma1Inf deg (max k n) (f n)) := by
  generalize hX : InfForm.all g = X at h
  cases h with
  | lit _ _ => cases hX
  | and _ _ => cases hX
  | or _ _ => cases hX
  | ex _ => cases hX
  | @bAll _ V f0 hV hf0 =>
    injection hX with hg
    exact ⟨V, f0, hg, hV, hf0⟩

theorem cutFree_bounding {deg : Nat} {α : E0} {k : Nat} {Γ : List InfForm}
    (hd : InfProof α 0 k Γ) (hk : deg + 2 ≤ k)
    (hΓ : ∀ X ∈ Γ, Sigma1Inf deg k X) :
    ∃ X ∈ Γ, EvalBounded (F (liftOrd deg α) k) X := by
  induction hd with
  | axLit hmem =>
    exact ⟨.lit true, hmem, rfl⟩
  | @and α0 β1 β2 k0 A B Γ0 hmem hb1 hn1 hb2 hn2 _ _ ih1 ih2 =>
    obtain ⟨hA, hB⟩ := inv_sigma1Inf_and (hΓ _ hmem)
    let K := iterStepParam (deg + 1) k0
    have hk_le_K : k0 ≤ K := le_iterStepParam (deg + 1) k0
    have hM1_le : F (liftOrd deg β1) k0 ≤ F (liftOrd deg α0) k0 :=
      Nat.le_trans (F_mono_right hk_le_K)
        (F_liftOrd_step hk hb1 (Nat.le_trans hn1 hk_le_K))
    have hM2_le : F (liftOrd deg β2) k0 ≤ F (liftOrd deg α0) k0 :=
      Nat.le_trans (F_mono_right hk_le_K)
        (F_liftOrd_step hk hb2 (Nat.le_trans hn2 hk_le_K))
    obtain ⟨X1, hX1_mem, hX1_ev⟩ := ih1 hk (fun X hX => by
      rcases List.mem_cons.mp hX with rfl | hm
      · exact hA
      · exact hΓ X hm)
    obtain ⟨X2, hX2_mem, hX2_ev⟩ := ih2 hk (fun X hX => by
      rcases List.mem_cons.mp hX with rfl | hm
      · exact hB
      · exact hΓ X hm)
    rcases List.mem_cons.mp hX1_mem with rfl | hm1
    · rcases List.mem_cons.mp hX2_mem with rfl | hm2
      · exact ⟨.and X1 X2, hmem,
          ⟨EvalBounded_mono hM1_le hX1_ev, EvalBounded_mono hM2_le hX2_ev⟩⟩
      · exact ⟨X2, hm2, EvalBounded_mono hM2_le hX2_ev⟩
    · exact ⟨X1, hm1, EvalBounded_mono hM1_le hX1_ev⟩
  | @or α0 β1 k0 A B Γ0 hmem hb1 hn1 _ ih =>
    obtain ⟨hA, hB⟩ := inv_sigma1Inf_or (hΓ _ hmem)
    let K := iterStepParam (deg + 1) k0
    have hk_le_K : k0 ≤ K := le_iterStepParam (deg + 1) k0
    have hM1_le : F (liftOrd deg β1) k0 ≤ F (liftOrd deg α0) k0 :=
      Nat.le_trans (F_mono_right hk_le_K)
        (F_liftOrd_step hk hb1 (Nat.le_trans hn1 hk_le_K))
    obtain ⟨X, hX_mem, hX_ev⟩ := ih hk (fun X hX => by
      rcases List.mem_cons.mp hX with rfl | hx1
      · exact hA
      · rcases List.mem_cons.mp hx1 with rfl | hm
        · exact hB
        · exact hΓ X hm)
    have hX_up := EvalBounded_mono hM1_le hX_ev
    rcases List.mem_cons.mp hX_mem with rfl | hx1
    · exact ⟨.or X B, hmem, .inl hX_up⟩
    · rcases List.mem_cons.mp hx1 with rfl | hm
      · exact ⟨.or A X, hmem, .inr hX_up⟩
      · exact ⟨X, hm, hX_up⟩
  | @ex α0 β1 k0 m f Γ0 hmem hm_le hb1 hn1 _ ih =>
    have hf := inv_sigma1Inf_ex (hΓ _ hmem) m
    rw [Nat.max_eq_left hm_le] at hf
    let K := iterStepParam (deg + 1) k0
    have hk_le_K : k0 ≤ K := le_iterStepParam (deg + 1) k0
    have hM1_le : F (liftOrd deg β1) k0 ≤ F (liftOrd deg α0) k0 :=
      Nat.le_trans (F_mono_right hk_le_K)
        (F_liftOrd_step hk hb1 (Nat.le_trans hn1 hk_le_K))
    obtain ⟨X, hX_mem, hX_ev⟩ := ih hk (fun X hX => by
      rcases List.mem_cons.mp hX with rfl | hm
      · exact hf
      · exact hΓ X hm)
    have hX_up := EvalBounded_mono hM1_le hX_ev
    rcases List.mem_cons.mp hX_mem with rfl | hm
    · have hm_lt : m ≤ F (liftOrd deg α0) k0 :=
        Nat.le_trans hm_le (Nat.le_of_lt (F_gt_self (liftOrd deg α0) k0))
      exact ⟨.ex f, hmem, ⟨m, hm_lt, hX_up⟩⟩
    · exact ⟨X, hm, hX_up⟩
  | @bump α0 β1 k0 Γ0 _ _ hb1 hn1 _ ih =>
    let K := iterStepParam (deg + 1) k0
    have hsp_le_K : stepParam k0 ≤ K :=
      iterStepParam_mono_depth (d1 := 1) (d2 := deg + 1) (by omega) k0
    have hk_le_sp : k0 ≤ stepParam k0 := le_stepParam k0
    have hk_le_K : k0 ≤ K := Nat.le_trans hk_le_sp hsp_le_K
    have hM1_le : F (liftOrd deg β1) (stepParam k0) ≤ F (liftOrd deg α0) k0 :=
      Nat.le_trans (F_mono_right hsp_le_K)
        (F_liftOrd_step hk hb1 (Nat.le_trans hn1 hk_le_K))
    obtain ⟨X, hX_mem, hX_ev⟩ := ih (Nat.le_trans hk hk_le_sp)
      (fun X hX => Sigma1Inf_mono hk_le_sp (hΓ X hX))
    exact ⟨X, hX_mem, EvalBounded_mono hM1_le hX_ev⟩
  | cut hr _ _ _ _ _ _ _ _ _ =>
    exact nomatch hr
  | @all α0 βf k0 g Γ0 hmem hb hn _ ih =>
    obtain ⟨V, f0, rfl, hV, hf0⟩ := inv_sigma1Inf_all (hΓ _ hmem)
    let M := F (liftOrd deg α0) k0
    let K := iterStepParam (deg + 1) k0
    have hbranch : ∀ n : Nat, n < V →
        EvalBounded M (.or (.lit (!decide (n < V))) (f0 n)) ∨
        ∃ C ∈ Γ0, EvalBounded M C := by
      intro n hn_lt
      let kn := max k0 n
      have hk0_le_kn : k0 ≤ kn := Nat.le_max_left k0 n
      have hkn_le_K : kn ≤ K := by
        have hV_K : V ≤ K := Nat.le_trans hV
          (iterStepParam_mono_depth (d1 := deg) (d2 := deg + 1) (by omega) k0)
        have hk0_K : k0 ≤ K := le_iterStepParam (deg + 1) k0
        exact Nat.max_le.mpr ⟨hk0_K, Nat.le_of_lt (Nat.lt_of_lt_of_le hn_lt hV_K)⟩
      have hM_n_le : F (liftOrd deg (βf n)) kn ≤ M :=
        Nat.le_trans (F_mono_right hkn_le_K)
          (F_liftOrd_step hk (hb n) (Nat.le_trans (hn n) hkn_le_K))
      obtain ⟨Y, hY_mem, hY_ev⟩ := ih n (Nat.le_trans hk hk0_le_kn) (fun Y hY => by
        rcases List.mem_cons.mp hY with rfl | hm
        · exact .or (.lit kn _) (hf0 n hn_lt)
        · exact Sigma1Inf_mono hk0_le_kn (hΓ Y hm))
      have hY_up := EvalBounded_mono hM_n_le hY_ev
      rcases List.mem_cons.mp hY_mem with rfl | hm
      · exact .inl hY_up
      · exact .inr ⟨Y, hm, hY_up⟩
    by_cases hC : ∃ C ∈ Γ0, EvalBounded M C
    · exact hC
    · refine ⟨.all (fun n => .or (.lit (!decide (n < V))) (f0 n)), hmem, fun n => ?_⟩
      by_cases hn_lt : n < V
      · rcases hbranch n hn_lt with hhd | hexC
        · exact hhd
        · exact absurd hexC hC
      · exact .inl (by have htrue : (!decide (n < V)) = true := by simp [hn_lt]
                       rw [htrue]; rfl)

/-! ## 3. Syntactic `Sigma1Form` Fragment of `Spec.PA.Form` -/

def formTermDepth : Form → Nat
  | .eq t u  => max (termDepth t) (termDepth u)
  | .lt t u  => max (termDepth t) (termDepth u)
  | .neg p   => formTermDepth p
  | .imp p q => max (formTermDepth p) (formTermDepth q)
  | .all _ p => formTermDepth p

/-- Syntactic `Σ⁰₁` fragment of `Spec.PA.Form` (atoms, negated atoms, `and`, `or`, `ex`, `bAll`). -/
inductive Sigma1Form : Form → Prop
  | eq (t u : Term) : Sigma1Form (.eq t u)
  | lt (t u : Term) : Sigma1Form (.lt t u)
  | negEq (t u : Term) : Sigma1Form (.neg (.eq t u))
  | negLt (t u : Term) : Sigma1Form (.neg (.lt t u))
  | and {p q : Form} : Sigma1Form p → Sigma1Form q → Sigma1Form (.and p q)
  | or {p q : Form} : Sigma1Form p → Sigma1Form q → Sigma1Form (.or p q)
  | ex (x : Nat) {p : Form} : Sigma1Form p → Sigma1Form (.ex x p)
  | bAll (x : Nat) (bound : Term) {p : Form} :
      x ∉ bound.vars → Sigma1Form p → Sigma1Form (.bAll x bound p)

theorem Sigma1Form.top : Sigma1Form Form.top := .eq .zero .zero
theorem Sigma1Form.bot : Sigma1Form Form.bot := .negEq .zero .zero
theorem Sigma1Form.le (t u : Term) : Sigma1Form (.le t u) := .lt t (.succ u)

theorem Sigma1Form.bEx (x : Nat) (bound : Term) {p : Form} (hp : Sigma1Form p) :
    Sigma1Form (.bEx x bound p) :=
  .ex x (.and (.lt (.var x) bound) hp)

theorem Sigma1Form.conjList : {fs : List Form} → (∀ f ∈ fs, Sigma1Form f) →
    Sigma1Form (TraceEncoding.conjList fs)
  | [], _ => .top
  | [f], hf => hf f (List.mem_singleton_self f)
  | f :: _ :: _, hf =>
    .and (hf f List.mem_cons_self)
      (Sigma1Form.conjList (fun h hh => hf h (List.mem_cons_of_mem _ hh)))

theorem Sigma1Form.disjList : {fs : List Form} → (∀ f ∈ fs, Sigma1Form f) →
    Sigma1Form (TraceEncoding.disjList fs)
  | [], _ => .bot
  | [f], hf => hf f (List.mem_singleton_self f)
  | f :: _ :: _, hf =>
    .or (hf f List.mem_cons_self)
      (Sigma1Form.disjList (fun h hh => hf h (List.mem_cons_of_mem _ hh)))

theorem sigma1Form_to_sigma1Inf {p : Form} (hp : Sigma1Form p) :
    ∀ {deg k : Nat} {env : Env},
    formTermDepth p ≤ deg →
    1 ≤ k →
    (∀ v : Nat, env v ≤ k) →
    Sigma1Inf deg k (translate env p) := by
  induction hp with
  | eq t u => intro _ k env _ _ _; exact .lit k _
  | lt t u => intro _ k env _ _ _; exact .lit k _
  | negEq t u => intro _ k env _ _ _; exact .lit k _
  | negLt t u => intro _ k env _ _ _; exact .lit k _
  | @and p q _ _ ihp ihq =>
    intro deg k env hdeg hk henv
    rw [translate_and]
    simp only [Form.and, formTermDepth] at hdeg
    exact .and (ihp (Nat.le_trans (Nat.le_max_left _ _) hdeg) hk henv)
               (ihq (Nat.le_trans (Nat.le_max_right _ _) hdeg) hk henv)
  | @or p q _ _ ihp ihq =>
    intro deg k env hdeg hk henv
    rw [translate_or]
    simp only [Form.or, formTermDepth] at hdeg
    exact .or (ihp (Nat.le_trans (Nat.le_max_left _ _) hdeg) hk henv)
              (ihq (Nat.le_trans (Nat.le_max_right _ _) hdeg) hk henv)
  | @ex x p _ ihp =>
    intro deg k env hdeg hk henv
    rw [translate_ex]
    simp only [Form.ex, formTermDepth] at hdeg
    refine .ex (fun m => ihp hdeg (Nat.le_trans hk (Nat.le_max_left k m))
      (env_update_le_max henv x m))
  | @bAll x bound p hx _ ihp =>
    intro deg k env hdeg hk henv
    rw [translate_bAll env x bound p hx]
    simp only [Form.bAll, formTermDepth] at hdeg
    have hb_deg : termDepth bound ≤ deg :=
      Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_left _ _) hdeg)
    have hp_deg : formTermDepth p ≤ deg :=
      Nat.le_trans (Nat.le_max_right _ _) hdeg
    have hV : bound.eval env ≤ iterStepParam deg k :=
      Nat.le_trans (term_eval_le_iterStepParam bound hk henv)
        (iterStepParam_mono_depth hb_deg k)
    refine .bAll hV (fun n _ => ihp hp_deg (Nat.le_trans hk (Nat.le_max_left k n))
      (env_update_le_max henv x n))

/-! ## 4. `Sigma1Form` Membership of `beepAtForm` and `seenByForm` -/

theorem sigma1_betaForm (b c idx val : Term) : Sigma1Form (betaForm b c idx val) :=
  .and (.lt _ _) (.bEx 11 _ (.eq _ _))

theorem sigma1_transArmForm (q : Nat) (readBit : Bool) (tr : Trans) :
    Sigma1Form (transArmForm q readBit tr) := by
  unfold transArmForm
  apply Sigma1Form.conjList
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact .eq _ _
  · exact .eq _ _
  · exact .eq _ _
  · cases tr.dir <;> exact .and (.eq _ _) (.eq _ _)

private theorem sigma1_tableArms : (q : Nat) → (tbl : Table) →
    ∀ f ∈ tableArms q tbl, Sigma1Form f
  | _, [], _, hf => nomatch hf
  | q, (tr0, tr1) :: rest, f, hf => by
    rcases List.mem_cons.mp hf with rfl | hf1
    · exact sigma1_transArmForm q false tr0
    · rcases List.mem_cons.mp hf1 with rfl | hf2
      · exact sigma1_transArmForm q true tr1
      · exact sigma1_tableArms (q + 1) rest f hf2

theorem sigma1_stepForm3 (M : Machine) : Sigma1Form (stepForm3 M) := by
  unfold stepForm3
  refine .bEx 20 _ (.bEx 21 _ (.bEx 22 _ (.bEx 23 _ ?_)))
  apply Sigma1Form.conjList
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact .eq _ _
  · exact .eq _ _
  · apply Sigma1Form.disjList
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hg1
    · apply Sigma1Form.conjList
      intro h hh
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl | rfl | rfl <;> exact .eq _ _
    · rcases List.mem_cons.mp hg1 with rfl | hg2
      · apply Sigma1Form.conjList
        intro h hh
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
        rcases hh with rfl | rfl | rfl | rfl
        · exact .le _ _
        · exact .eq _ _
        · exact .eq _ _
        · exact .eq _ _
      · exact sigma1_tableArms 0 M.table g hg2

theorem sigma1_countStepForm (qBeep : Nat) : Sigma1Form (countStepForm qBeep) := by
  unfold countStepForm
  apply Sigma1Form.disjList
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact .and (.eq _ _) (.eq _ _)
  · exact .and (.lt _ _) (.eq _ _)
  · exact .and (.lt _ _) (.eq _ _)

theorem sigma1_beepAtForm (M : Machine) (qBeep : Nat) (tTerm : Term)
    (ht : 10 ∉ tTerm.vars) : Sigma1Form (beepAtForm M qBeep tTerm) := by
  unfold beepAtForm
  have htSucc : 10 ∉ (Term.succ tTerm).vars := ht
  refine .ex 2 (.ex 3 (.ex 4 (.ex 5 (.ex 6 (.ex 7 ?_)))))
  apply Sigma1Form.conjList
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl
  · apply Sigma1Form.conjList
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl <;> exact sigma1_betaForm _ _ _ _
  · refine .bAll 10 _ htSucc ?_
    refine .bEx 12 _ (.bEx 13 _ (.bEx 14 _ (.bEx 16 _ (.bEx 17 _ (.bEx 18 _ ?_)))))
    apply Sigma1Form.conjList
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl
    · apply Sigma1Form.conjList
      intro h hh
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl | rfl <;> exact sigma1_betaForm _ _ _ _
    · apply Sigma1Form.conjList
      intro h hh
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl | rfl <;> exact sigma1_betaForm _ _ _ _
    · exact sigma1_stepForm3 M
  · exact sigma1_betaForm _ _ _ _

theorem sigma1_seenByForm (M : Machine) (qBeep : Nat) (nTerm tTerm : Term)
    (ht : 10 ∉ tTerm.vars) : Sigma1Form (seenByForm M qBeep nTerm tTerm) := by
  unfold seenByForm
  refine .ex 2 (.ex 3 (.ex 4 (.ex 5 (.ex 6 (.ex 7 (.ex 8 (.ex 9 ?_)))))))
  apply Sigma1Form.conjList
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl
  · apply Sigma1Form.conjList
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> exact sigma1_betaForm _ _ _ _
  · refine .bAll 10 _ ht ?_
    refine .bEx 12 _ (.bEx 13 _ (.bEx 14 _ (.bEx 15 _
      (.bEx 16 _ (.bEx 17 _ (.bEx 18 _ (.bEx 19 _ ?_)))))))
    apply Sigma1Form.conjList
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · apply Sigma1Form.conjList
      intro h hh
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl | rfl | rfl <;> exact sigma1_betaForm _ _ _ _
    · apply Sigma1Form.conjList
      intro h hh
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl | rfl | rfl <;> exact sigma1_betaForm _ _ _ _
    · exact sigma1_stepForm3 M
    · exact sigma1_countStepForm qBeep
  · refine .bEx 12 _ (.bEx 13 _ (.bEx 14 _ (.bEx 15 _ (.and ?_ (.lt _ _)))))
    apply Sigma1Form.conjList
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> exact sigma1_betaForm _ _ _ _

/-! ## 5. General `Π⁰₂` Bounding Theorem Below `ε₀` -/

private def baseEnv (n : Nat) : Env :=
  Env.update (fun _ => 0) 0 n

private theorem baseEnv_le (n : Nat) {k : Nat} (hn : n ≤ k) :
    ∀ v : Nat, baseEnv n v ≤ k := by
  intro v
  unfold baseEnv Env.update
  by_cases h : v = 0
  · simp [h, hn]
  · simp [h]

private theorem max_witness_below
    {body : Form}
    (hSound : ∀ m : Nat, ∃ t : Nat, body.holds ((baseEnv m).update 1 t)) :
    (k0 : Nat) → ∃ T : Nat, ∀ m : Nat, m < k0 →
      ∃ t : Nat, t ≤ T ∧ body.holds ((baseEnv m).update 1 t)
  | 0 => ⟨0, fun _ hm => nomatch hm⟩
  | k0 + 1 => by
    obtain ⟨T0, ih⟩ := max_witness_below hSound k0
    obtain ⟨tk, htk⟩ := hSound k0
    refine ⟨max T0 tk, fun m hm => ?_⟩
    by_cases heq : m = k0
    · subst heq
      exact ⟨tk, Nat.le_max_right T0 tk, htk⟩
    · obtain ⟨t, ht, hbody⟩ := ih m (by omega)
      exact ⟨t, Nat.le_trans ht (Nat.le_max_left T0 tk), hbody⟩

/-- General `Π⁰₂` Fast-Growing Hierarchy bounding theorem for `Spec.PA.Derives (.all 0 (.ex 1 body))`:
    Note that in `Ordinal.lean`, `F α 0 = 1` for every `α : E0` (`F_zero_eq_one`), whereas for all
    `x ≥ 1` (`max n 1`), `F α (max n 1)` grows arbitrarily large with `α < ε₀`. -/
theorem pa_derives_pi02_bounded
    {body : Form}
    (hSigma1 : Sigma1Form body)
    (hFree : ∀ v ∈ body.freeVars, v = 0 ∨ v = 1)
    (hDer : Derives (.all 0 (.ex 1 body))) :
    ∃ α : E0, ∀ n : Nat, ∃ t : Nat,
      t ≤ F α (max n 1) ∧
      ∀ env : Env, env 0 = n → env 1 = t → body.holds env := by
  obtain ⟨α_cf, k0, hk0, hcf⟩ := pa_to_cutFree hDer
  let deg := formTermDepth (.ex 1 body)
  let K0 := max k0 (deg + 2)
  have hTrue : SentenceTrue (.all 0 (.ex 1 body)) := pa_sound hDer
  have hSound : ∀ m : Nat, ∃ t : Nat, body.holds ((baseEnv m).update 1 t) := by
    intro m
    have hall := hTrue (baseEnv m) m
    have hex : (Form.ex 1 body).holds (baseEnv m) := by
      have heq : (baseEnv m).update 0 m = baseEnv m := by
        funext v; unfold baseEnv Env.update; by_cases hv : v = 0 <;> simp [hv]
      rwa [heq] at hall
    exact Classical.byContradiction fun hno =>
      hex fun t hbt => hno ⟨t, hbt⟩
  obtain ⟨T_fin, hT_fin⟩ := max_witness_below hSound K0
  let γ := liftOrd deg α_cf
  refine ⟨addNat γ T_fin, fun n => ?_⟩
  have hpos_arg : 1 ≤ max n 1 := Nat.le_max_right n 1
  by_cases hn_lt : n < K0
  · obtain ⟨t, ht_le, hholds⟩ := hT_fin n hn_lt
    have hF_ge : T_fin ≤ F (addNat γ T_fin) (max n 1) := by
      have := F_addNat_pos γ T_fin hpos_arg
      omega
    refine ⟨t, Nat.le_trans ht_le hF_ge, fun env he0 he1 => ?_⟩
    refine (form_holds_congr body ?_).mp hholds
    intro v hv
    rcases hFree v hv with rfl | rfl
    · simp [baseEnv, Env.update, he0]
    · simp [Env.update, he1]
  · have hn_ge : K0 ≤ n := by omega
    have hn_pos : 1 ≤ n := by omega
    have hmax_eq : max n 1 = n := Nat.max_eq_left hn_pos
    have hd_all := hcf (Nat.le_trans (Nat.le_max_left k0 _) hn_ge)
      (fun _ => 0) (fun _ => Nat.zero_le n)
    have hd_inst := inv_all hd_all (SubCtx.refl _) n
    rw [Nat.max_eq_left (Nat.le_refl n)] at hd_inst
    have hd_ex : InfProof α_cf 0 n [translate (baseEnv n) (.ex 1 body)] :=
      hd_inst
    have hsig : Sigma1Inf deg n (translate (baseEnv n) (.ex 1 body)) :=
      sigma1Form_to_sigma1Inf (.ex 1 hSigma1) (Nat.le_refl deg) hn_pos
        (baseEnv_le n (Nat.le_refl n))
    obtain ⟨X, hX_mem, hX_ev⟩ := cutFree_bounding hd_ex
      (Nat.le_trans (Nat.le_max_right k0 (deg + 2)) hn_ge)
      (fun Y hY => by rcases List.mem_singleton.mp hY with rfl; exact hsig)
    rcases List.mem_singleton.mp hX_mem with rfl
    rw [translate_ex] at hX_ev
    obtain ⟨t, ht_le, ht_ev⟩ := hX_ev
    have ht_holds : body.holds ((baseEnv n).update 1 t) :=
      (translate_holds body ((baseEnv n).update 1 t)).mp (EvalBounded_holdsInf ht_ev)
    have hF_mono_ord : F γ n ≤ F (addNat γ T_fin) (max n 1) := by
      rw [hmax_eq]
      have := F_addNat_pos γ T_fin hn_pos
      omega
    refine ⟨t, Nat.le_trans ht_le hF_mono_ord, fun env he0 he1 => ?_⟩
    refine (form_holds_congr body ?_).mp ht_holds
    intro v hv
    rcases hFree v hv with rfl | rfl
    · simp [baseEnv, Env.update, he0]
    · simp [Env.update, he1]

end BeeperPA.CutElim
