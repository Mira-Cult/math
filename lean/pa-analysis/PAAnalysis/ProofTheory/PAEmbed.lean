import PAAnalysis.ProofTheory.InfProof

/-!
# Embedding Finitary Hilbert `PA.Derives` into `InfProof`

Translates every finitary proof `d : BeeperPA.Spec.PA.Derives p` into a normed infinitary
Tait derivation `InfProof α r k [translate env p]` for all sufficiently large `k ≥ k0` and
all environments `env` bounded by `k`, then applies `cut_elim` to obtain a cut-free (`r = 0`)
derivation below `ε₀`.
-/
set_option autoImplicit false

namespace BeeperPA.CutElim

open BeeperPA.Spec
open BeeperPA.Spec.PA
open BeeperPA.Ordinal
open BeeperPA.Ordinal.E0

/-! ## 1. Term Depth and Polynomial Evaluation Bound via `iterStepParam` -/

def termDepth : Term → Nat
  | .var _   => 0
  | .zero    => 0
  | .succ t  => termDepth t + 1
  | .add t u => max (termDepth t) (termDepth u) + 1
  | .mul t u => max (termDepth t) (termDepth u) + 1

theorem term_eval_le_iterStepParam : (t : Term) → {k : Nat} → {env : Env} →
    1 ≤ k → (∀ v : Nat, env v ≤ k) →
    t.eval env ≤ iterStepParam (termDepth t) k
  | .var i, _, _, _, henv => henv i
  | .zero, _, _, _, _ => Nat.zero_le _
  | .succ t, k, env, hk, henv => by
    have ih := term_eval_le_iterStepParam t hk henv
    let M := iterStepParam (termDepth t) k
    have hM1 : 1 ≤ M := Nat.le_trans hk (le_iterStepParam (termDepth t) k)
    change t.eval env + 1 ≤ M * M + 2 * M
    have hMsq : 1 ≤ M * M := Nat.mul_le_mul hM1 hM1
    omega
  | .add t u, k, env, hk, henv => by
    let d := max (termDepth t) (termDepth u)
    let M := iterStepParam d k
    have ht : t.eval env ≤ M := Nat.le_trans (term_eval_le_iterStepParam t hk henv)
      (iterStepParam_mono_depth (Nat.le_max_left _ _) k)
    have hu : u.eval env ≤ M := Nat.le_trans (term_eval_le_iterStepParam u hk henv)
      (iterStepParam_mono_depth (Nat.le_max_right _ _) k)
    change t.eval env + u.eval env ≤ M * M + 2 * M
    omega
  | .mul t u, k, env, hk, henv => by
    let d := max (termDepth t) (termDepth u)
    let M := iterStepParam d k
    have ht : t.eval env ≤ M := Nat.le_trans (term_eval_le_iterStepParam t hk henv)
      (iterStepParam_mono_depth (Nat.le_max_left _ _) k)
    have hu : u.eval env ≤ M := Nat.le_trans (term_eval_le_iterStepParam u hk henv)
      (iterStepParam_mono_depth (Nat.le_max_right _ _) k)
    have hmul : t.eval env * u.eval env ≤ M * M := Nat.mul_le_mul ht hu
    change t.eval env * u.eval env ≤ M * M + 2 * M
    omega

theorem env_update_le_max {env : Env} {k : Nat} (henv : ∀ v : Nat, env v ≤ k)
    (x val : Nat) : ∀ v : Nat, (env.update x val) v ≤ max k val := by
  intro v
  unfold Env.update
  by_cases h : v = x
  · simp [h, Nat.le_max_right]
  · simp [h, Nat.le_trans (henv v) (Nat.le_max_left k val)]

/-! ## 2. Cut-Free Infinitary Proofs of Individual PA Axioms -/

private theorem mem1 {X : InfForm} {Γ : List InfForm} : X ∈ X :: Γ :=
  List.mem_cons_self
private theorem mem2 {X Y : InfForm} {Γ : List InfForm} : Y ∈ X :: Y :: Γ :=
  List.mem_cons_of_mem _ (List.mem_cons_self)
private theorem mem3 {X Y Z : InfForm} {Γ : List InfForm} : Z ∈ X :: Y :: Z :: Γ :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))
private theorem mem4 {W X Y Z : InfForm} {Γ : List InfForm} : Z ∈ W :: X :: Y :: Z :: Γ :=
  List.mem_cons_of_mem _ mem3
private theorem mem5 {V W X Y Z : InfForm} {Γ : List InfForm} : Z ∈ V :: W :: X :: Y :: Z :: Γ :=
  List.mem_cons_of_mem _ mem4
private theorem mem6 {U V W X Y Z : InfForm} {Γ : List InfForm} :
    Z ∈ U :: V :: W :: X :: Y :: Z :: Γ :=
  List.mem_cons_of_mem _ mem5

private theorem embed_k1 (p q : Form) (env : Env) {k : Nat}
    (hk : 2 * paRank p + 4 ≤ k) :
    InfProof (ofNat (2 * paRank p + 3)) 0 k [translate env (.imp p (.imp q p))] := by
  let r0 := paRank p
  have hP : RankLe r0 (translate env p) := RankLe_translate p env
  refine .or mem1 (ofNat_strictMono (m := 2 * r0 + 2) (by omega)) (by rw [norm_ofNat]; omega) ?_
  refine .or mem2 (ofNat_strictMono (m := 2 * r0 + 1) (by omega)) (by rw [norm_ofNat]; omega) ?_
  exact tautology hP (by omega) mem3 mem2

private theorem embed_k2 (p q s : Form) (env : Env) {k : Nat}
    (hk : 2 * max (paRank p) (max (paRank q) (paRank s)) + 8 ≤ k) :
    InfProof (ofNat (2 * max (paRank p) (max (paRank q) (paRank s)) + 7)) 0 k
      [translate env (.imp (.imp p (.imp q s)) (.imp (.imp p q) (.imp p s)))] := by
  let m := max (paRank p) (max (paRank q) (paRank s))
  let P := translate env p
  let Q := translate env q
  let S := translate env s
  have hP : RankLe m P := RankLe_mono (Nat.le_max_left _ _) (RankLe_translate p env)
  have hQ : RankLe m Q := RankLe_mono
    (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) (RankLe_translate q env)
  have hS : RankLe m S := RankLe_mono
    (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) (RankLe_translate s env)
  have heq : translate env (.imp (.imp p (.imp q s)) (.imp (.imp p q) (.imp p s))) =
      .or (.and P (.and Q S.neg)) (.or (.and P Q.neg) (.or P.neg S)) := by
    simp [translate, InfForm.neg, P, Q, S]
  rw [heq]
  -- Unpack 3 disjunctions: (+7 -> +6 -> +5 -> +4)
  refine .or mem1 (ofNat_strictMono (m := 2 * m + 6) (by omega)) (by rw [norm_ofNat]; omega) ?_
  refine .or mem2 (ofNat_strictMono (m := 2 * m + 5) (by omega)) (by rw [norm_ofNat]; omega) ?_
  refine .or mem2 (ofNat_strictMono (m := 2 * m + 4) (by omega)) (by rw [norm_ofNat]; omega) ?_
  -- Context head is now: P.neg :: S :: (.and P Q.neg) :: _ :: (.and P (.and Q S.neg)) :: _
  refine .and mem3
    (ofNat_strictMono (m := 2 * m + 1) (by omega)) (by rw [norm_ofNat]; omega)
    (ofNat_strictMono (m := 2 * m + 3) (by omega)) (by rw [norm_ofNat]; omega) ?_ ?_
  · -- Branch 1: P :: P.neg :: ...
    exact tautology hP (by omega) mem2 mem1
  · -- Branch 2: Q.neg :: P.neg :: S :: (.and P Q.neg) :: _ :: (.and P (.and Q S.neg)) :: _
    refine .and mem6
      (ofNat_strictMono (m := 2 * m + 1) (by omega)) (by rw [norm_ofNat]; omega)
      (ofNat_strictMono (m := 2 * m + 2) (by omega)) (by rw [norm_ofNat]; omega) ?_ ?_
    · exact tautology hP (by omega) mem3 mem1
    · -- Subbranch: (.and Q S.neg) :: Q.neg :: P.neg :: S :: ...
      refine .and mem1
        (ofNat_strictMono (m := 2 * m + 1) (by omega)) (by rw [norm_ofNat]; omega)
        (ofNat_strictMono (m := 2 * m + 1) (by omega)) (by rw [norm_ofNat]; omega) ?_ ?_
      · exact tautology hQ (by omega) mem3 mem1
      · exact tautology hS (by omega) mem1 mem5

private theorem embed_k3 (p q : Form) (env : Env) {k : Nat}
    (hk : 2 * max (paRank p) (paRank q) + 6 ≤ k) :
    InfProof (ofNat (2 * max (paRank p) (paRank q) + 4)) 0 k
      [translate env (.imp (.imp (.neg q) (.neg p)) (.imp p q))] := by
  let m := max (paRank p) (paRank q)
  let P := translate env p
  let Q := translate env q
  have hP : RankLe m P := RankLe_mono (Nat.le_max_left _ _) (RankLe_translate p env)
  have hQ : RankLe m Q := RankLe_mono (Nat.le_max_right _ _) (RankLe_translate q env)
  have heq : translate env (.imp (.imp (.neg q) (.neg p)) (.imp p q)) =
      .or (.and Q.neg P) (.or P.neg Q) := by
    simp [translate, InfForm.neg, P, Q]
  rw [heq]
  refine .or mem1 (ofNat_strictMono (m := 2 * m + 3) (by omega)) (by rw [norm_ofNat]; omega) ?_
  refine .or mem2 (ofNat_strictMono (m := 2 * m + 2) (by omega)) (by rw [norm_ofNat]; omega) ?_
  -- Head: P.neg :: Q :: (.and Q.neg P) :: ...
  refine .and mem3
    (ofNat_strictMono (m := 2 * m + 1) (by omega)) (by rw [norm_ofNat]; omega)
    (ofNat_strictMono (m := 2 * m + 1) (by omega)) (by rw [norm_ofNat]; omega) ?_ ?_
  · exact tautology hQ (by omega) mem1 mem3
  · exact tautology hP (by omega) mem2 mem1

private theorem embed_allDist (x : Nat) (p q : Form) (env : Env) {k : Nat}
    (hk : 2 * max (paRank p) (paRank q) + 8 ≤ k) :
    InfProof (ofNat (2 * max (paRank p) (paRank q) + 7)) 0 k
      [translate env (.imp (.all x (.imp p q)) (.imp (.all x p) (.all x q)))] := by
  let m := max (paRank p) (paRank q)
  let P := fun n => translate (env.update x n) p
  let Q := fun n => translate (env.update x n) q
  have hP : ∀ n, RankLe m (P n) :=
    fun n => RankLe_mono (Nat.le_max_left _ _) (RankLe_translate p (env.update x n))
  have hQ : ∀ n, RankLe m (Q n) :=
    fun n => RankLe_mono (Nat.le_max_right _ _) (RankLe_translate q (env.update x n))
  have heq : translate env (.imp (.all x (.imp p q)) (.imp (.all x p) (.all x q))) =
      .or (.ex (fun n => .and (P n) (Q n).neg))
        (.or (.ex (fun n => (P n).neg)) (.all Q)) := by
    simp only [translate, InfForm.neg]
    congr 1
    · congr 1; funext n; simp [P, Q]
  rw [heq]
  refine .or mem1 (ofNat_strictMono (m := 2 * m + 6) (by omega)) (by rw [norm_ofNat]; omega) ?_
  refine .or mem2 (ofNat_strictMono (m := 2 * m + 5) (by omega)) (by rw [norm_ofNat]; omega) ?_
  -- Head: (.ex ¬P) :: (.all Q) :: (.ex (P ∧ ¬Q)) :: ...
  refine .all mem2 (fun _ => ofNat_strictMono (m := 2 * m + 4) (by omega))
    (fun n => by rw [norm_ofNat]; omega) (fun n => ?_)
  -- Head at max k n: Q n :: (.ex ¬P) :: (.all Q) :: (.ex (P ∧ ¬Q)) :: ...
  refine .ex mem4 (Nat.le_max_right k n)
    (ofNat_strictMono (m := 2 * m + 3) (by omega)) (by rw [norm_ofNat]; omega) ?_
  -- Head: (.and (P n) (Q n).neg) :: Q n :: (.ex ¬P) :: ...
  refine .and mem1
    (ofNat_strictMono (m := 2 * m + 2) (by omega)) (by rw [norm_ofNat]; omega)
    (ofNat_strictMono (m := 2 * m + 1) (by omega)) (by rw [norm_ofNat]; omega) ?_ ?_
  · -- P n :: (.and ...) :: Q n :: (.ex ¬P) :: ...
    refine .ex mem4 (Nat.le_max_right k n)
      (ofNat_strictMono (m := 2 * m + 1) (by omega)) (by rw [norm_ofNat]; omega) ?_
    exact tautology (hP n) (by omega) mem1 mem2
  · exact tautology (hQ n) (by omega) mem1 mem3

private theorem embed_allVacuous (x : Nat) (p : Form) (hx : x ∉ p.freeVars) (env : Env) {k : Nat}
    (hk : 2 * paRank p + 4 ≤ k) :
    InfProof (ofNat (2 * paRank p + 3)) 0 k [translate env (.imp p (.all x p))] := by
  let r0 := paRank p
  have hP : RankLe r0 (translate env p) := RankLe_translate p env
  refine .or mem1 (ofNat_strictMono (m := 2 * r0 + 2) (by omega)) (by rw [norm_ofNat]; omega) ?_
  refine .all mem2 (fun _ => ofNat_strictMono (m := 2 * r0 + 1) (by omega))
    (fun n => by rw [norm_ofNat]; omega) (fun n => ?_)
  have heq : translate (env.update x n) p = translate env p := by
    apply translate_congr
    intro v hv
    unfold Env.update
    have hne : v ≠ x := fun hh => hx (hh ▸ hv)
    simp [hne]
  rw [heq]
  exact tautology hP (by omega) mem2 mem1

private theorem embed_allElim (x : Nat) (t : Term) (p : Form) (hs : SafeSubst x t p)
    (env : Env) {k : Nat}
    (hk : 2 * paRank p + 4 + termDepth t ≤ k)
    (henv : ∀ v : Nat, env v ≤ k) :
    InfProof (addNat (ofNat (2 * paRank p + 3)) (termDepth t)) 0 k
      [translate env (.imp (.all x p) (p.subst x t))] := by
  let r0 := paRank p
  let d := termDepth t
  let β := ofNat (2 * r0 + 3)
  have h1β : (1 : E0) ≤ β := by
    have hlt : (0 : E0) < β := ofNat_strictMono (m := 0) (by omega)
    exact add_one_le_of_lt hlt
  apply bump_iter h1β d (by omega) (by rw [norm_ofNat]; omega)
  let K := iterStepParam d k
  have hK_ge : k ≤ K := le_iterStepParam d k
  have hm_le : t.eval env ≤ K := term_eval_le_iterStepParam t (by omega) henv
  rw [translate, translate_subst p env hs]
  simp only [translate, InfForm.neg]
  refine .or mem1 (ofNat_strictMono (m := 2 * r0 + 2) (by omega)) (by rw [norm_ofNat]; omega) ?_
  refine .ex mem1 hm_le (ofNat_strictMono (m := 2 * r0 + 1) (by omega))
    (by rw [norm_ofNat]; omega) ?_
  exact tautology (RankLe_translate p (env.update x (t.eval env))) (by omega) mem1 mem3

private theorem embed_eqSubst (x : Nat) (t u : Term) (p : Form)
    (ht : SafeSubst x t p) (hu : SafeSubst x u p) (env : Env) {k : Nat}
    (hk : 2 * paRank p + 4 ≤ k) :
    InfProof (ofNat (2 * paRank p + 3)) 0 k
      [translate env (.imp (.eq t u) (.imp (p.subst x t) (p.subst x u)))] := by
  let r0 := paRank p
  simp only [translate, InfForm.neg]
  refine .or mem1 (ofNat_strictMono (m := 2 * r0 + 2) (by omega)) (by rw [norm_ofNat]; omega) ?_
  refine .or mem2 (ofNat_strictMono (m := 2 * r0 + 1) (by omega)) (by rw [norm_ofNat]; omega) ?_
  by_cases heval : t.eval env = u.eval env
  · rw [translate_subst p env ht, translate_subst p env hu, heval]
    exact tautology (RankLe_translate p (env.update x (u.eval env))) (by omega) mem1 mem2
  · have htrue : (!decide (t.eval env = u.eval env)) = true := by simp [heval]
    rw [htrue]
    exact .axLit mem3

private theorem embed_pa2 (t u : Term) (env : Env) {k : Nat} (hk : 2 ≤ k) :
    InfProof (ofNat 1) 0 k [translate env (.imp (.eq (.succ t) (.succ u)) (.eq t u))] := by
  let a := t.eval env
  let b := u.eval env
  have heq : translate env (.imp (.eq (.succ t) (.succ u)) (.eq t u)) =
      .or (.lit (!decide (a + 1 = b + 1))) (.lit (decide (a = b))) := rfl
  rw [heq]
  refine .or mem1 (ofNat_strictMono (m := 0) (by omega)) (by rw [norm_ofNat]; omega) ?_
  by_cases h : a = b
  · have h2 : decide (a = b) = true := decide_eq_true h
    rw [h2]; exact .axLit mem2
  · have h1 : (!decide (a + 1 = b + 1)) = true := by simp; omega
    rw [h1]; exact .axLit mem1

private theorem embed_ltSucc (t u : Term) (env : Env) {k : Nat} (hk : 4 ≤ k) :
    InfProof (ofNat 4) 0 k
      [translate env (.iff (.lt t (.succ u)) (.or (.lt t u) (.eq t u)))] := by
  let a := t.eval env
  let b := u.eval env
  have heq : translate env (.iff (.lt t (.succ u)) (.or (.lt t u) (.eq t u))) =
      .and (.or (.lit (!decide (a < b + 1))) (.or (.lit (decide (a < b))) (.lit (decide (a = b)))))
           (.or (.and (.lit (!decide (a < b))) (.lit (!decide (a = b)))) (.lit (decide (a < b + 1)))) := by
    simp only [Form.iff, translate_and]
    simp only [translate, translate_or, InfForm.neg, Term.eval]
    rfl
  rw [heq]
  refine .and mem1
    (ofNat_strictMono (m := 3) (by omega)) (by rw [norm_ofNat]; omega)
    (ofNat_strictMono (m := 3) (by omega)) (by rw [norm_ofNat]; omega) ?_ ?_
  · refine .or mem1 (ofNat_strictMono (m := 2) (by omega)) (by rw [norm_ofNat]; omega) ?_
    refine .or mem2 (ofNat_strictMono (m := 1) (by omega)) (by rw [norm_ofNat]; omega) ?_
    by_cases h1 : a < b + 1
    · by_cases h2 : a < b
      · have ht : decide (a < b) = true := decide_eq_true h2
        rw [ht]; exact .axLit mem1
      · have he : a = b := by omega
        have ht : decide (a = b) = true := decide_eq_true he
        rw [ht]; exact .axLit mem2
    · have ht : (!decide (a < b + 1)) = true := by simp [h1]
      rw [ht]; exact .axLit mem3
  · refine .or mem1 (ofNat_strictMono (m := 2) (by omega)) (by rw [norm_ofNat]; omega) ?_
    refine .and mem1
      (ofNat_strictMono (m := 1) (by omega)) (by rw [norm_ofNat]; omega)
      (ofNat_strictMono (m := 1) (by omega)) (by rw [norm_ofNat]; omega) ?_ ?_
    · by_cases h2 : a < b
      · have ht : decide (a < b + 1) = true := decide_eq_true (by omega)
        rw [ht]; exact .axLit mem3
      · have ht : (!decide (a < b)) = true := by simp [h2]
        rw [ht]; exact .axLit mem1
    · by_cases he : a = b
      · have ht : decide (a < b + 1) = true := decide_eq_true (by omega)
        rw [ht]; exact .axLit mem3
      · have ht : (!decide (a = b)) = true := by simp [he]
        rw [ht]; exact .axLit mem1

private theorem ind_branch_aux {r0 : Nat} {P : Nat → InfForm}
    (hP : ∀ v : Nat, RankLe r0 (P v)) :
    (n : Nat) → {M : Nat} → {Γ : List InfForm} →
    2 * r0 + 2 + 2 * n ≤ M →
    (P 0).neg ∈ Γ →
    InfForm.ex (fun v => .and (P v) (P (v + 1)).neg) ∈ Γ →
    InfProof (ofNat (2 * r0 + 1 + 2 * n)) 0 M (P n :: Γ)
  | 0, _, _, hM, h0mem, _ =>
    tautology (hP 0) (by omega) (List.mem_cons_of_mem _ h0mem) mem1
  | m + 1, M, Γ, hM, h0mem, hexmem => by
    have hm_le : m ≤ M := by omega
    refine .ex (List.mem_cons_of_mem _ hexmem) hm_le
      (ofNat_strictMono (m := 2 * r0 + 2 + 2 * m) (by omega))
      (by rw [norm_ofNat]; omega) ?_
    refine .and mem1
      (ofNat_strictMono (m := 2 * r0 + 1 + 2 * m) (by omega)) (by rw [norm_ofNat]; omega)
      (ofNat_strictMono (m := 2 * r0 + 1) (by omega)) (by rw [norm_ofNat]; omega) ?_ ?_
    · exact ind_branch_aux hP m (by omega)
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h0mem))
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hexmem))
    · exact tautology (hP (m + 1)) (by omega) mem1 mem3

private theorem embed_ind (x : Nat) (p : Form)
    (h0 : SafeSubst x .zero p) (hs : SafeSubst x (.succ (.var x)) p)
    (env : Env) {k : Nat} (hk : 2 * paRank p + 6 ≤ k) :
    InfProof (addNat E0.omega 4) 0 k [translate env (inductionAx x p)] := by
  let r0 := paRank p
  let P := fun v => translate (env.update x v) p
  have hP : ∀ v, RankLe r0 (P v) := fun v => RankLe_translate p (env.update x v)
  have heq : translate env (inductionAx x p) =
      .or (P 0).neg (.or (.ex (fun v => .and (P v) (P (v + 1)).neg)) (.all P)) := by
    simp only [inductionAx, translate, translate_subst p env h0, Term.eval, InfForm.neg]
    congr 2; congr 1
    congr 1; funext v
    rw [translate_subst p (env.update x v) hs]
    have hev : (Term.succ (.var x)).eval (env.update x v) = v + 1 := by
      simp [Term.eval, Env.update]
    rw [hev, env_update_self]
    simp [P]
  rw [heq]
  have hnorm_w : norm E0.omega = 1 := norm_omega_eq
  have h1w : (1 : E0) ≤ E0.omega := one_le_omegaPow 1
  refine .or mem1 (addNat_lt_addNat (m := 3) (by omega))
    (by have := norm_addNat_le E0.omega 3; omega) ?_
  refine .or mem2 (addNat_lt_addNat (m := 2) (by omega))
    (by have := norm_addNat_le E0.omega 2; omega) ?_
  refine .all mem2 (fun _ => addNat_lt_addNat (m := 1) (by omega))
    (fun n => by have := norm_addNat_le E0.omega 1; omega) (fun n => ?_)
  let Kn := max k n
  have hKn_ge : k ≤ Kn := Nat.le_max_left k n
  have hn_le : n ≤ Kn := Nat.le_max_right k n
  refine .bump (by omega) h1w (lt_add_one E0.omega)
    (by omega) ?_
  have hM_bound : 2 * r0 + 2 + 2 * n ≤ stepParam Kn := by
    unfold stepParam
    have h1 : 2 * r0 + 2 ≤ Kn := by omega
    have h2 : Kn ≤ Kn * Kn := by
      have hk1 : 1 ≤ Kn := by omega
      simpa using Nat.mul_le_mul_right Kn hk1
    omega
  exact weaken_ord (le_of_lt_e0 (ofNat_lt_omega _))
    (ind_branch_aux hP n hM_bound mem3 mem1)

/-! ## 3. Full Embedding of `PA.Derives` and Cut-Free Extraction -/

theorem embed_pa {p : Form} (hd : Derives p) :
    ∃ (α : E0) (r k0 : Nat), 2 ≤ k0 ∧ norm α ≤ k0 ∧
      ∀ {k : Nat}, k0 ≤ k → ∀ env : Env, (∀ v : Nat, env v ≤ k) →
        InfProof α r k [translate env p] := by
  induction hd with
  | @mp p q _ _ ih1 ih2 =>
    obtain ⟨α1, r1, k1, hk1, hn1, hd1⟩ := ih1
    obtain ⟨α2, r2, k2, _, hn2, hd2⟩ := ih2
    let r := max (max r1 r2) (paRank p + 1)
    let k0 := max k1 k2 + 1
    refine ⟨maxE0 α1 α2 + 1, r, k0, by omega, ?_, ?_⟩
    · have h1 := norm_add_one_le (maxE0 α1 α2)
      have h2 := norm_maxE0_le (a := α1) (b := α2) (k := max k1 k2)
        (Nat.le_trans hn1 (Nat.le_max_left _ _))
        (Nat.le_trans hn2 (Nat.le_max_right _ _))
      dsimp only [k0]
      omega
    · intro k hk env henv
      have e1_raw := hd1 (Nat.le_trans (Nat.le_max_left k1 k2) (by omega)) env henv
      have e2_raw := hd2 (Nat.le_trans (Nat.le_max_right k1 k2) (by omega)) env henv
      have e1_r : InfProof α1 r k [translate env (.imp p q)] := weaken_rank (by omega) e1_raw
      have e2_r : InfProof α2 r k [translate env p] := weaken_rank (by omega) e2_raw
      have e1_inv := inv_or e1_r (SubCtx.refl _)
      have e2_wk : InfProof α2 r k [translate env p, translate env q] :=
        weaken_ctx e2_r (fun X hX => by
          rcases List.mem_singleton.mp hX with rfl
          exact mem1)
      exact .cut (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _))
        (RankLe_translate p env)
        (lt_of_le_of_lt_e0 (le_maxE0_right α1 α2) (lt_add_one _))
        (by omega)
        (lt_of_le_of_lt_e0 (le_maxE0_left α1 α2) (lt_add_one _))
        (by omega)
        e2_wk e1_inv
  | @gen x p _ ih =>
    obtain ⟨α1, r1, k1, hk1, hn1, hd1⟩ := ih
    refine ⟨α1 + 1, r1, k1 + 1, by omega,
      Nat.le_trans (norm_add_one_le α1) (by omega), ?_⟩
    intro k hk env henv
    refine .all mem1 (fun _ => lt_add_one α1)
      (fun n => by omega) (fun n => ?_)
    have he := hd1 (by omega) (env.update x n) (env_update_le_max henv x n)
    exact weaken_ctx he (fun X hX => by
      rcases List.mem_singleton.mp hX with rfl
      exact mem1)
  | k1 p q =>
    refine ⟨ofNat (2 * paRank p + 3), 0, 2 * paRank p + 4, by omega,
      by rw [norm_ofNat]; omega, fun hk env _ => embed_k1 p q env hk⟩
  | k2 p q s =>
    let m := max (paRank p) (max (paRank q) (paRank s))
    refine ⟨ofNat (2 * m + 7), 0, 2 * m + 8, by omega,
      by rw [norm_ofNat]; omega, fun hk env _ => embed_k2 p q s env hk⟩
  | k3 p q =>
    let m := max (paRank p) (paRank q)
    refine ⟨ofNat (2 * m + 4), 0, 2 * m + 6, by omega,
      by rw [norm_ofNat]; omega, fun hk env _ => embed_k3 p q env hk⟩
  | allDist x p q =>
    let m := max (paRank p) (paRank q)
    refine ⟨ofNat (2 * m + 7), 0, 2 * m + 8, by omega,
      by rw [norm_ofNat]; omega, fun hk env _ => embed_allDist x p q env hk⟩
  | allVacuous x p hx =>
    refine ⟨ofNat (2 * paRank p + 3), 0, 2 * paRank p + 4, by omega,
      by rw [norm_ofNat]; omega, fun hk env _ => embed_allVacuous x p hx env hk⟩
  | allElim x t p hs =>
    let r0 := paRank p
    let d := termDepth t
    refine ⟨addNat (ofNat (2 * r0 + 3)) d, 0, 2 * r0 + 4 + d, by omega, ?_,
      fun hk env henv => embed_allElim x t p hs env hk henv⟩
    have := norm_addNat_le (ofNat (2 * r0 + 3)) d
    rw [norm_ofNat] at this
    omega
  | eqRefl t =>
    refine ⟨ofNat 1, 0, 2, by omega, by rw [norm_ofNat]; omega, fun _ env _ => ?_⟩
    have ht : translate env (.eq t t) = .lit true := by simp [translate]
    rw [ht]; exact .axLit mem1
  | eqSubst x t u p ht hu =>
    refine ⟨ofNat (2 * paRank p + 3), 0, 2 * paRank p + 4, by omega,
      by rw [norm_ofNat]; omega, fun hk env _ => embed_eqSubst x t u p ht hu env hk⟩
  | pa1 t =>
    refine ⟨ofNat 1, 0, 2, by omega, by rw [norm_ofNat]; omega, fun _ env _ => ?_⟩
    have ht : translate env (.neg (.eq (.succ t) .zero)) = .lit true := by
      simp [translate, InfForm.neg, Term.eval]
    rw [ht]; exact .axLit mem1
  | pa2 t u =>
    refine ⟨ofNat 1, 0, 2, by omega, by rw [norm_ofNat]; omega,
      fun hk env _ => embed_pa2 t u env hk⟩
  | pa3 t =>
    refine ⟨ofNat 1, 0, 2, by omega, by rw [norm_ofNat]; omega, fun _ env _ => ?_⟩
    have ht : translate env (.eq (.add t .zero) t) = .lit true := by
      simp [translate, Term.eval]
    rw [ht]; exact .axLit mem1
  | pa4 t u =>
    refine ⟨ofNat 1, 0, 2, by omega, by rw [norm_ofNat]; omega, fun _ env _ => ?_⟩
    have ht : translate env (.eq (.add t (.succ u)) (.succ (.add t u))) = .lit true := by
      simp [translate, Term.eval, Nat.add_assoc]
    rw [ht]; exact .axLit mem1
  | pa5 t =>
    refine ⟨ofNat 1, 0, 2, by omega, by rw [norm_ofNat]; omega, fun _ env _ => ?_⟩
    have ht : translate env (.eq (.mul t .zero) .zero) = .lit true := by
      simp [translate, Term.eval]
    rw [ht]; exact .axLit mem1
  | pa6 t u =>
    refine ⟨ofNat 1, 0, 2, by omega, by rw [norm_ofNat]; omega, fun _ env _ => ?_⟩
    have ht : translate env (.eq (.mul t (.succ u)) (.add (.mul t u) t)) = .lit true := by
      simp [translate, Term.eval, Nat.mul_succ]
    rw [ht]; exact .axLit mem1
  | ltZero t =>
    refine ⟨ofNat 1, 0, 2, by omega, by rw [norm_ofNat]; omega, fun _ env _ => ?_⟩
    have ht : translate env (.neg (.lt t .zero)) = .lit true := by
      simp [translate, InfForm.neg, Term.eval]
    rw [ht]; exact .axLit mem1
  | ltSucc t u =>
    refine ⟨ofNat 4, 0, 4, by omega, by rw [norm_ofNat]; exact Nat.le_refl 4,
      fun hk env _ => embed_ltSucc t u env hk⟩
  | ind x p h0 hs =>
    refine ⟨addNat E0.omega 4, 0, 2 * paRank p + 6, by omega, ?_,
      fun hk env _ => embed_ind x p h0 hs env hk⟩
    have := norm_addNat_le E0.omega 4
    rw [norm_omega_eq] at this
    omega

/-- Combine Hilbert embedding with `< ε₀` cut-elimination to obtain a cut-free `ω`-proof. -/
theorem pa_to_cutFree {p : Form} (hd : Derives p) :
    ∃ (α : E0) (k0 : Nat), 2 ≤ k0 ∧
      ∀ {k : Nat}, k0 ≤ k → ∀ env : Env, (∀ v : Nat, env v ≤ k) →
        InfProof α 0 k [translate env p] := by
  obtain ⟨α0, r, k0, hk0, _, hemb⟩ := embed_pa hd
  refine ⟨iterOmegaPow r α0, k0, hk0, ?_⟩
  intro k hk env henv
  exact cut_elim r (Nat.le_trans hk0 hk) (hemb hk env henv)

end BeeperPA.CutElim
