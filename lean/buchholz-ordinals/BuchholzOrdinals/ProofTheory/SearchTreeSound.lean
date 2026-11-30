import BuchholzOrdinals.ProofTheory.GuardN

/-!
# Schütte–Buchholz Search Tree Invariants & `Π¹₁-CA` Soundness Direction (`§4.13b`, Part 1)

Establishes:
1. Syntactic rank and variable invariants (`nnfRank_toArithNNF`, `nnfFreeSetVars`,
   `nnfFreeNumVars`, `evalArithNNF_congr`) for `ArithNNF`.
2. Reachable `TreeState` invariants (`StateInv`, `stateAt_inv`, `stateAt_prefix_bits`,
   `stateAt_prefix_exPool`, `stateAt_step_4k_bit`) for `stateAt`.
3. Direction 1 (`pi11_soundness`) of `Π¹₁` comprehension: if `n ∈ S_tree`, then
   `∀¹ Y α^N(n, Y)` holds in `InfProof` via `omega_elim_single` on `S_tree`.
-/
set_option autoImplicit false

namespace BuchholzOrdinals.ProofTheory

open PALogic.Spec
open L2Logic
open BuchholzOrdinals
open BuchholzOrdinals.Ordinal

/-! ## 1. `ArithNNF` Rank, Free Variables, and Congruence -/

theorem nnfRank_toArithNNF : (p : L2.Form) → (pos : Bool) →
    nnfRank (toArithNNF pos p) ≤ l2Rank p
  | .eq _ _, _ => Nat.le_refl 0
  | .lt _ _, _ => Nat.le_refl 0
  | .mem _ _, _ => Nat.le_refl 0
  | .neg p, pos => nnfRank_toArithNNF p (!pos)
  | .imp p q, pos => by
    have hp := fun b => nnfRank_toArithNNF p b
    have hq := fun b => nnfRank_toArithNNF q b
    cases pos with
    | true =>
      change max (nnfRank (toArithNNF false p)) (nnfRank (toArithNNF true q)) + 1 ≤
        max (l2Rank p) (l2Rank q) + 1
      have h1 := hp false; have h2 := hq true; omega
    | false =>
      change max (nnfRank (toArithNNF true p)) (nnfRank (toArithNNF false q)) + 1 ≤
        max (l2Rank p) (l2Rank q) + 1
      have h1 := hp true; have h2 := hq false; omega
  | .all0 z p, pos => by
    have hp := fun b => nnfRank_toArithNNF p b
    cases pos with
    | true =>
      change nnfRank (toArithNNF true p) + 2 ≤ l2Rank p + 2
      have h1 := hp true; omega
    | false =>
      change nnfRank (toArithNNF false p) + 2 ≤ l2Rank p + 2
      have h1 := hp false; omega
  | .all1 _ p, _ => by
    change 0 ≤ l2Rank p + 2
    omega

def nnfFreeSetVars : ArithNNF → List Nat
  | .eq _ _ _  => []
  | .lt _ _ _  => []
  | .mem _ _ Z => [Z]
  | .and A B   => nnfFreeSetVars A ++ nnfFreeSetVars B
  | .or  A B   => nnfFreeSetVars A ++ nnfFreeSetVars B
  | .all0 _ A  => nnfFreeSetVars A
  | .ex0  _ A  => nnfFreeSetVars A

def nnfFreeNumVars : ArithNNF → List Nat
  | .eq _ t u  => t.vars ++ u.vars
  | .lt _ t u  => t.vars ++ u.vars
  | .mem _ t _ => t.vars
  | .and A B   => nnfFreeNumVars A ++ nnfFreeNumVars B
  | .or  A B   => nnfFreeNumVars A ++ nnfFreeNumVars B
  | .all0 z A  => (nnfFreeNumVars A).filter (· != z)
  | .ex0  z A  => (nnfFreeNumVars A).filter (· != z)

theorem nnfFreeSetVars_toArithNNF : (p : L2.Form) → (pos : Bool) →
    ∀ Z ∈ nnfFreeSetVars (toArithNNF pos p), Z ∈ p.freeSetVars
  | .eq _ _, _, _, h => nomatch h
  | .lt _ _, _, _, h => nomatch h
  | .mem _ _, _, _, h => h
  | .neg p, pos, Z, h => nnfFreeSetVars_toArithNNF p (!pos) Z h
  | .imp p q, pos, Z, h => by
    cases pos with
    | true =>
      rcases List.mem_append.mp h with hl | hr
      · exact List.mem_append_left _ (nnfFreeSetVars_toArithNNF p false Z hl)
      · exact List.mem_append_right _ (nnfFreeSetVars_toArithNNF q true Z hr)
    | false =>
      rcases List.mem_append.mp h with hl | hr
      · exact List.mem_append_left _ (nnfFreeSetVars_toArithNNF p true Z hl)
      · exact List.mem_append_right _ (nnfFreeSetVars_toArithNNF q false Z hr)
  | .all0 _ p, pos, Z, h => by
    cases pos with
    | true => exact nnfFreeSetVars_toArithNNF p true Z h
    | false => exact nnfFreeSetVars_toArithNNF p false Z h
  | .all1 _ _, _, _, h => nomatch h

theorem nnfFreeNumVars_toArithNNF : (p : L2.Form) → (pos : Bool) →
    ∀ v ∈ nnfFreeNumVars (toArithNNF pos p), v ∈ p.freeNumVars
  | .eq _ _, _, _, h => h
  | .lt _ _, _, _, h => h
  | .mem _ _, _, _, h => h
  | .neg p, pos, v, h => nnfFreeNumVars_toArithNNF p (!pos) v h
  | .imp p q, pos, v, h => by
    cases pos with
    | true =>
      rcases List.mem_append.mp h with hl | hr
      · exact List.mem_append_left _ (nnfFreeNumVars_toArithNNF p false v hl)
      · exact List.mem_append_right _ (nnfFreeNumVars_toArithNNF q true v hr)
    | false =>
      rcases List.mem_append.mp h with hl | hr
      · exact List.mem_append_left _ (nnfFreeNumVars_toArithNNF p true v hl)
      · exact List.mem_append_right _ (nnfFreeNumVars_toArithNNF q false v hr)
  | .all0 z p, pos, v, h => by
    cases pos with
    | true =>
      obtain ⟨hv, hne⟩ := List.mem_filter.mp h
      exact List.mem_filter.mpr ⟨nnfFreeNumVars_toArithNNF p true v hv, hne⟩
    | false =>
      obtain ⟨hv, hne⟩ := List.mem_filter.mp h
      exact List.mem_filter.mpr ⟨nnfFreeNumVars_toArithNNF p false v hv, hne⟩
  | .all1 _ _, _, _, h => nomatch h

theorem evalArithNNF_congr : (φ : ArithNNF) → {e0 e0' : PA.Env} → {e1 e1' : CodeSetEnv} →
    (∀ v ∈ nnfFreeNumVars φ, e0 v = e0' v) →
    (∀ Z ∈ nnfFreeSetVars φ, e1 Z = e1' Z) →
    evalArithNNF e0 e1 φ = evalArithNNF e0' e1' φ
  | .eq pos t u, _, _, _, _, h0, _ => by
    simp [evalArithNNF,
      term_eval_congr t (fun v hv => h0 v (List.mem_append_left _ hv)),
      term_eval_congr u (fun v hv => h0 v (List.mem_append_right _ hv))]
  | .lt pos t u, _, _, _, _, h0, _ => by
    simp [evalArithNNF,
      term_eval_congr t (fun v hv => h0 v (List.mem_append_left _ hv)),
      term_eval_congr u (fun v hv => h0 v (List.mem_append_right _ hv))]
  | .mem pos t Z, _, _, _, _, h0, h1 => by
    simp [evalArithNNF, term_eval_congr t h0, h1 Z (by simp [nnfFreeSetVars])]
  | .and A B, _, _, _, _, h0, h1 => by
    simp [evalArithNNF,
      evalArithNNF_congr A (fun v hv => h0 v (List.mem_append_left _ hv))
        (fun Z hZ => h1 Z (List.mem_append_left _ hZ)),
      evalArithNNF_congr B (fun v hv => h0 v (List.mem_append_right _ hv))
        (fun Z hZ => h1 Z (List.mem_append_right _ hZ))]
  | .or A B, _, _, _, _, h0, h1 => by
    simp [evalArithNNF,
      evalArithNNF_congr A (fun v hv => h0 v (List.mem_append_left _ hv))
        (fun Z hZ => h1 Z (List.mem_append_left _ hZ)),
      evalArithNNF_congr B (fun v hv => h0 v (List.mem_append_right _ hv))
        (fun Z hZ => h1 Z (List.mem_append_right _ hZ))]
  | .all0 z A, e0, e0', e1, e1', h0, h1 => by
    simp only [evalArithNNF]
    congr 1; funext m; congr 1
    refine evalArithNNF_congr A ?_ h1
    intro v hv
    unfold PA.Env.update
    by_cases hvz : v = z
    · simp [hvz]
    · simp [hvz, h0 v (List.mem_filter.mpr ⟨hv, bne_iff_ne.mpr hvz⟩)]
  | .ex0 z A, e0, e0', e1, e1', h0, h1 => by
    simp only [evalArithNNF]
    congr 1; funext m; congr 1
    refine evalArithNNF_congr A ?_ h1
    intro v hv
    unfold PA.Env.update
    by_cases hvz : v = z
    · simp [hvz]
    · simp [hvz, h0 v (List.mem_filter.mpr ⟨hv, bne_iff_ne.mpr hvz⟩)]

/-! ## 2. Reachable `TreeState` Invariants (`StateInv`) and Prefix Monotonicity -/

structure StateInv (φ0 : ArithNNF) (d : Nat) (st : TreeState) : Prop where
  bits_len     : st.bits.length = (d + 3) / 4
  queue_len    : st.queue.length ≤ d + 1
  exPool_len   : st.exPool.length ≤ d
  queue_rank   : ∀ item ∈ st.queue, nnfRank item.1 ≤ nnfRank φ0
  exPool_rank  : ∀ item ∈ st.exPool, nnfRank (.ex0 item.1 item.2.1) ≤ nnfRank φ0
  queue_setV   : ∀ item ∈ st.queue, ∀ Z ∈ nnfFreeSetVars item.1, Z ∈ nnfFreeSetVars φ0
  exPool_setV  : ∀ item ∈ st.exPool, ∀ Z ∈ nnfFreeSetVars (.ex0 item.1 item.2.1), Z ∈ nnfFreeSetVars φ0

theorem stepTreeState_inv {φ0 : ArithNNF} {YVar : Nat} {baseEnv0 : PA.Env}
    {d : Nat} {st st' : TreeState} {c : Nat}
    (hInv : StateInv φ0 d st)
    (hStep : stepTreeState YVar baseEnv0 d st c = some st') :
    StateInv φ0 (d + 1) st' := by
  unfold stepTreeState at hStep
  by_cases hd0 : d % 4 == 0
  · simp only [hd0, ↓reduceIte] at hStep
    have hmod : d % 4 = 0 := beq_iff_eq.mp hd0
    cases c with
    | zero =>
      injection hStep with hEq; subst hEq
      refine ⟨?_, ?_, ?_, hInv.queue_rank, hInv.exPool_rank, hInv.queue_setV, hInv.exPool_setV⟩
      · simp [hInv.bits_len]; omega
      · dsimp only; have := hInv.queue_len; omega
      · dsimp only; have := hInv.exPool_len; omega
    | succ c1 =>
      cases c1 with
      | zero =>
        injection hStep with hEq; subst hEq
        refine ⟨?_, ?_, ?_, hInv.queue_rank, hInv.exPool_rank, hInv.queue_setV, hInv.exPool_setV⟩
        · simp [hInv.bits_len]; omega
        · dsimp only; have := hInv.queue_len; omega
        · dsimp only; have := hInv.exPool_len; omega
      | succ _ => nomatch hStep
  · simp only [hd0, Bool.false_eq_true, ↓reduceIte] at hStep
    have hne0 : d % 4 ≠ 0 := fun h => hd0 (beq_iff_eq.mpr h)
    have hbits_step : (d + 3) / 4 = (d + 1 + 3) / 4 := by omega
    by_cases hd2 : d % 4 == 2
    · simp only [hd2, ↓reduceIte] at hStep
      by_cases hc0 : c == 0
      · simp only [hc0, ↓reduceIte] at hStep
        cases hex : st.exPool[(nUnpair (nUnpair (d / 4)).1).1]? with
        | none =>
          rw [hex] at hStep; injection hStep with hEq; subst hEq
          exact ⟨hInv.bits_len.trans hbits_step, by have := hInv.queue_len; omega,
            by have := hInv.exPool_len; omega, hInv.queue_rank, hInv.exPool_rank,
            hInv.queue_setV, hInv.exPool_setV⟩
        | some triple =>
          rcases triple with ⟨z, A, loc⟩
          rw [hex] at hStep; injection hStep with hEq; subst hEq
          have hmem_ex : (z, A, loc) ∈ st.exPool := List.mem_of_getElem? hex
          have hrk_ex := hInv.exPool_rank (z, A, loc) hmem_ex
          have hsv_ex := hInv.exPool_setV (z, A, loc) hmem_ex
          refine ⟨hInv.bits_len.trans hbits_step, ?_, ?_, ?_, hInv.exPool_rank, ?_, hInv.exPool_setV⟩
          · simp; have := hInv.queue_len; omega
          · dsimp only; have := hInv.exPool_len; omega
          · intro item hitem
            rcases List.mem_append.mp hitem with hl | hr
            · exact hInv.queue_rank item hl
            · rcases List.mem_singleton.mp hr with rfl
              change nnfRank A ≤ nnfRank φ0
              change nnfRank A + 2 ≤ nnfRank φ0 at hrk_ex; omega
          · intro item hitem Z hZ
            rcases List.mem_append.mp hitem with hl | hr
            · exact hInv.queue_setV item hl Z hZ
            · rcases List.mem_singleton.mp hr with rfl
              exact hsv_ex Z hZ
      · simp [hc0] at hStep
    · simp only [hd2, Bool.false_eq_true, ↓reduceIte] at hStep
      cases hq : st.queue with
      | nil =>
        rw [hq] at hStep
        by_cases hc0 : c == 0
        · simp only [hc0, ↓reduceIte, Option.some.injEq] at hStep; subst hStep
          exact ⟨hInv.bits_len.trans hbits_step, by simp [hq],
            by have := hInv.exPool_len; omega, by simp [hq], hInv.exPool_rank,
            by simp [hq], hInv.exPool_setV⟩
        · simp [hc0] at hStep
      | cons head rest =>
        rw [hq] at hStep
        rcases head with ⟨φ, loc⟩
        have h_head_rk : nnfRank φ ≤ nnfRank φ0 :=
          hInv.queue_rank (φ, loc) (hq ▸ List.mem_cons_self)
        have h_rest_rk : ∀ item ∈ rest, nnfRank item.1 ≤ nnfRank φ0 :=
          fun item hm => hInv.queue_rank item (hq ▸ List.mem_cons_of_mem _ hm)
        have h_head_sv : ∀ Z ∈ nnfFreeSetVars φ, Z ∈ nnfFreeSetVars φ0 :=
          hInv.queue_setV (φ, loc) (hq ▸ List.mem_cons_self)
        have h_rest_sv : ∀ item ∈ rest, ∀ Z ∈ nnfFreeSetVars item.1, Z ∈ nnfFreeSetVars φ0 :=
          fun item hm => hInv.queue_setV item (hq ▸ List.mem_cons_of_mem _ hm)
        have h_rest_len : rest.length ≤ d := by
          have := hInv.queue_len; rw [hq, List.length_cons] at this; omega
        cases φ with
        | eq pos t u =>
          by_cases hc0 : c == 0
          · simp only [hc0, ↓reduceIte, Option.some.injEq] at hStep; subst hStep
            exact ⟨hInv.bits_len.trans hbits_step, by dsimp only; omega,
              by dsimp only; have := hInv.exPool_len; omega, h_rest_rk, hInv.exPool_rank,
              h_rest_sv, hInv.exPool_setV⟩
          · simp [hc0] at hStep
        | lt pos t u =>
          by_cases hc0 : c == 0
          · simp only [hc0, ↓reduceIte, Option.some.injEq] at hStep; subst hStep
            exact ⟨hInv.bits_len.trans hbits_step, by dsimp only; omega,
              by dsimp only; have := hInv.exPool_len; omega, h_rest_rk, hInv.exPool_rank,
              h_rest_sv, hInv.exPool_setV⟩
          · simp [hc0] at hStep
        | mem pos t Z =>
          by_cases hc0 : c == 0
          · simp only [hc0, ↓reduceIte] at hStep
            by_cases hZY : Z == YVar
            · simp only [hZY, ↓reduceIte] at hStep
              cases hbit : st.bits[t.eval (applyLoc baseEnv0 loc)]? with
              | some _ =>
                rw [hbit] at hStep; injection hStep with hEq; subst hEq
                exact ⟨hInv.bits_len.trans hbits_step, by dsimp only; omega,
                  by dsimp only; have := hInv.exPool_len; omega, h_rest_rk, hInv.exPool_rank,
                  h_rest_sv, hInv.exPool_setV⟩
              | none =>
                rw [hbit] at hStep; injection hStep with hEq; subst hEq
                refine ⟨hInv.bits_len.trans hbits_step, by simp; omega,
                  by dsimp only; have := hInv.exPool_len; omega, ?_, hInv.exPool_rank, ?_, hInv.exPool_setV⟩
                · intro item hm
                  rcases List.mem_append.mp hm with hl | hr
                  · exact h_rest_rk item hl
                  · rcases List.mem_singleton.mp hr with rfl; exact h_head_rk
                · intro item hm Z' hZ'
                  rcases List.mem_append.mp hm with hl | hr
                  · exact h_rest_sv item hl Z' hZ'
                  · rcases List.mem_singleton.mp hr with rfl; exact h_head_sv Z' hZ'
            · simp only [hZY, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hStep
              subst hStep
              exact ⟨hInv.bits_len.trans hbits_step, by dsimp only; omega,
                by dsimp only; have := hInv.exPool_len; omega, h_rest_rk, hInv.exPool_rank,
                h_rest_sv, hInv.exPool_setV⟩
          · simp [hc0] at hStep
        | or A B =>
          by_cases hc0 : c == 0
          · simp only [hc0, ↓reduceIte, Option.some.injEq] at hStep; subst hStep
            refine ⟨hInv.bits_len.trans hbits_step, by simp; omega,
              by dsimp only; have := hInv.exPool_len; omega, ?_, hInv.exPool_rank, ?_, hInv.exPool_setV⟩
            · intro item hm
              rcases List.mem_append.mp hm with hl | hr
              · exact h_rest_rk item hl
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                rcases hr with rfl | rfl
                · change nnfRank A ≤ nnfRank φ0
                  change max (nnfRank A) (nnfRank B) + 1 ≤ nnfRank φ0 at h_head_rk; omega
                · change nnfRank B ≤ nnfRank φ0
                  change max (nnfRank A) (nnfRank B) + 1 ≤ nnfRank φ0 at h_head_rk; omega
            · intro item hm Z hZ
              rcases List.mem_append.mp hm with hl | hr
              · exact h_rest_sv item hl Z hZ
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                rcases hr with rfl | rfl
                · exact h_head_sv Z (List.mem_append_left _ hZ)
                · exact h_head_sv Z (List.mem_append_right _ hZ)
          · simp [hc0] at hStep
        | and A B =>
          cases c with
          | zero =>
            injection hStep with hEq; subst hEq
            refine ⟨hInv.bits_len.trans hbits_step, by simp; omega,
              by dsimp only; have := hInv.exPool_len; omega, ?_, hInv.exPool_rank, ?_, hInv.exPool_setV⟩
            · intro item hm
              rcases List.mem_append.mp hm with hl | hr
              · exact h_rest_rk item hl
              · rcases List.mem_singleton.mp hr with rfl
                change nnfRank A ≤ nnfRank φ0
                change max (nnfRank A) (nnfRank B) + 1 ≤ nnfRank φ0 at h_head_rk; omega
            · intro item hm Z hZ
              rcases List.mem_append.mp hm with hl | hr
              · exact h_rest_sv item hl Z hZ
              · rcases List.mem_singleton.mp hr with rfl
                exact h_head_sv Z (List.mem_append_left _ hZ)
          | succ c1 =>
            cases c1 with
            | zero =>
              injection hStep with hEq; subst hEq
              refine ⟨hInv.bits_len.trans hbits_step, by simp; omega,
                by dsimp only; have := hInv.exPool_len; omega, ?_, hInv.exPool_rank, ?_, hInv.exPool_setV⟩
              · intro item hm
                rcases List.mem_append.mp hm with hl | hr
                · exact h_rest_rk item hl
                · rcases List.mem_singleton.mp hr with rfl
                  change nnfRank B ≤ nnfRank φ0
                  change max (nnfRank A) (nnfRank B) + 1 ≤ nnfRank φ0 at h_head_rk; omega
              · intro item hm Z hZ
                rcases List.mem_append.mp hm with hl | hr
                · exact h_rest_sv item hl Z hZ
                · rcases List.mem_singleton.mp hr with rfl
                  exact h_head_sv Z (List.mem_append_right _ hZ)
            | succ _ => nomatch hStep
        | ex0 z A =>
          by_cases hc0 : c == 0
          · simp only [hc0, ↓reduceIte, Option.some.injEq] at hStep; subst hStep
            refine ⟨hInv.bits_len.trans hbits_step, by dsimp only; omega,
              by simp; have := hInv.exPool_len; omega, h_rest_rk, ?_, h_rest_sv, ?_⟩
            · intro item hm
              rcases List.mem_append.mp hm with hl | hr
              · exact hInv.exPool_rank item hl
              · rcases List.mem_singleton.mp hr with rfl
                exact h_head_rk
            · intro item hm Z hZ
              rcases List.mem_append.mp hm with hl | hr
              · exact hInv.exPool_setV item hl Z hZ
              · rcases List.mem_singleton.mp hr with rfl
                exact h_head_sv Z hZ
          · simp [hc0] at hStep
        | all0 z A =>
          injection hStep with hEq; subst hEq
          refine ⟨hInv.bits_len.trans hbits_step, by simp; omega,
            by dsimp only; have := hInv.exPool_len; omega, ?_, hInv.exPool_rank, ?_, hInv.exPool_setV⟩
          · intro item hm
            rcases List.mem_append.mp hm with hl | hr
            · exact h_rest_rk item hl
            · rcases List.mem_singleton.mp hr with rfl
              change nnfRank A ≤ nnfRank φ0
              change nnfRank A + 2 ≤ nnfRank φ0 at h_head_rk; omega
          · intro item hm Z hZ
            rcases List.mem_append.mp hm with hl | hr
            · exact h_rest_sv item hl Z hZ
            · rcases List.mem_singleton.mp hr with rfl
              exact h_head_sv Z hZ

theorem stateAtAux_inv [HydraRule] {φ0 : ArithNNF} {YVar : Nat} {baseEnv0 : PA.Env} :
    ∀ (d : Nat) (st : TreeState) (path : List Nat) {st' : TreeState},
    StateInv φ0 d st →
    stateAtAux YVar baseEnv0 d st path = some st' →
    StateInv φ0 (d + path.length) st'
  | d, st, [], _, hInv, hEq => by
    injection hEq with h; subst h; simpa using hInv
  | d, st, c :: cs, _, hInv, hEq => by
    simp only [stateAtAux] at hEq
    cases hst : stepTreeState YVar baseEnv0 d st c with
    | none => rw [hst] at hEq; nomatch hEq
    | some st1 =>
      rw [hst] at hEq
      have hInv1 := stepTreeState_inv hInv hst
      have ih := stateAtAux_inv (d + 1) st1 cs hInv1 hEq
      have heq_len : d + 1 + cs.length = d + (c :: cs).length := by simp; omega
      rwa [heq_len] at ih

theorem stateAt_inv [HydraRule] {φ0 : ArithNNF} {YVar : Nat} {baseEnv0 : PA.Env}
    {path : List Nat} {st : TreeState}
    (h : stateAt φ0 YVar baseEnv0 path = some st) :
    StateInv φ0 path.length st := by
  have hInit : StateInv φ0 0 (initTreeState φ0) := by
    refine ⟨rfl, Nat.le_refl 1, Nat.le_refl 0, ?_, ?_, ?_, ?_⟩
    · intro item hm; rcases List.mem_singleton.mp hm with rfl; exact Nat.le_refl _
    · intro _ hm; nomatch hm
    · intro item hm Z hZ; rcases List.mem_singleton.mp hm with rfl; exact hZ
    · intro _ hm; nomatch hm
  simpa using stateAtAux_inv 0 (initTreeState φ0) path hInit h

/-- Every single step of `stepTreeState` only appends to `bits` and `exPool`! -/
theorem stepTreeState_monotone_lists {YVar : Nat} {baseEnv0 : PA.Env}
    {d : Nat} {st st' : TreeState} {c : Nat}
    (hStep : stepTreeState YVar baseEnv0 d st c = some st') :
    (∀ (k : Nat) (b : Bool), st.bits[k]? = some b → st'.bits[k]? = some b) ∧
    (∀ (k1 : Nat) (x : Nat × ArithNNF × List (Nat × Nat)),
      st.exPool[k1]? = some x → st'.exPool[k1]? = some x) := by
  unfold stepTreeState at hStep
  have h_app : ∀ {α : Type} (xs ys : List α) (i : Nat) (v : α),
      xs[i]? = some v → (xs ++ ys)[i]? = some v := by
    intro α xs ys i v hi
    have hlt : i < xs.length := by
      apply Classical.byContradiction
      intro hge
      rw [List.getElem?_eq_none (by omega)] at hi
      nomatch hi
    rw [List.getElem?_append_left hlt, hi]
  by_cases hd0 : d % 4 == 0
  · simp only [hd0, ↓reduceIte] at hStep
    cases c with
    | zero =>
      injection hStep with h; subst h
      exact ⟨fun k b hk => h_app st.bits [false] k b hk, fun _ _ h => h⟩
    | succ c1 =>
      cases c1 with
      | zero =>
        injection hStep with h; subst h
        exact ⟨fun k b hk => h_app st.bits [true] k b hk, fun _ _ h => h⟩
      | succ _ => nomatch hStep
  · simp only [hd0, Bool.false_eq_true, ↓reduceIte] at hStep
    by_cases hd2 : d % 4 == 2
    · simp only [hd2, ↓reduceIte] at hStep
      by_cases hc0 : c == 0
      · simp only [hc0, ↓reduceIte] at hStep
        cases hex : st.exPool[(nUnpair (nUnpair (d / 4)).1).1]? with
        | none => rw [hex] at hStep; injection hStep with h; subst h; exact ⟨fun _ _ h => h, fun _ _ h => h⟩
        | some tr =>
          rcases tr with ⟨z, A, loc⟩
          rw [hex] at hStep; injection hStep with h; subst h
          exact ⟨fun _ _ h => h, fun _ _ h => h⟩
      · simp [hc0] at hStep
    · simp only [hd2, Bool.false_eq_true, ↓reduceIte] at hStep
      cases hq : st.queue with
      | nil =>
        rw [hq] at hStep
        by_cases hc0 : c == 0
        · simp only [hc0, ↓reduceIte, Option.some.injEq] at hStep; subst hStep
          exact ⟨fun _ _ h => h, fun _ _ h => h⟩
        · simp [hc0] at hStep
      | cons hd tl =>
        rw [hq] at hStep
        rcases hd with ⟨φ, loc⟩
        cases φ with
        | eq _ _ _ | lt _ _ _ | or _ _ =>
          by_cases hc0 : c == 0
          · simp only [hc0, ↓reduceIte, Option.some.injEq] at hStep; subst hStep
            exact ⟨fun _ _ h => h, fun _ _ h => h⟩
          · simp [hc0] at hStep
        | mem pos t Z =>
          by_cases hc0 : c == 0
          · simp only [hc0, ↓reduceIte] at hStep
            by_cases hZY : Z == YVar
            · simp only [hZY, ↓reduceIte] at hStep
              cases hbit : st.bits[t.eval (applyLoc baseEnv0 loc)]? <;>
                (rw [hbit] at hStep; injection hStep with h; subst h;
                 exact ⟨fun _ _ h => h, fun _ _ h => h⟩)
            · simp only [hZY, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hStep
              subst hStep; exact ⟨fun _ _ h => h, fun _ _ h => h⟩
          · simp [hc0] at hStep
        | and _ _ =>
          cases c with
          | zero => injection hStep with h; subst h; exact ⟨fun _ _ h => h, fun _ _ h => h⟩
          | succ c1 =>
            cases c1 with
            | zero => injection hStep with h; subst h; exact ⟨fun _ _ h => h, fun _ _ h => h⟩
            | succ _ => nomatch hStep
        | ex0 z A =>
          by_cases hc0 : c == 0
          · simp only [hc0, ↓reduceIte, Option.some.injEq] at hStep; subst hStep
            exact ⟨fun _ _ h => h, fun k1 x hk => h_app st.exPool [(z, A, loc)] k1 x hk⟩
          · simp [hc0] at hStep
        | all0 _ _ =>
          injection hStep with h; subst h; exact ⟨fun _ _ h => h, fun _ _ h => h⟩

theorem stateAtAux_monotone_lists [HydraRule] {YVar : Nat} {baseEnv0 : PA.Env} :
    ∀ (d : Nat) (st : TreeState) (p2 : List Nat) {st' : TreeState},
    stateAtAux YVar baseEnv0 d st p2 = some st' →
    (∀ (k : Nat) (b : Bool), st.bits[k]? = some b → st'.bits[k]? = some b) ∧
    (∀ (k1 : Nat) (x : Nat × ArithNNF × List (Nat × Nat)),
      st.exPool[k1]? = some x → st'.exPool[k1]? = some x)
  | _, st, [], _, hEq => by
    injection hEq with h; subst h; exact ⟨fun _ _ h => h, fun _ _ h => h⟩
  | d, st, c :: cs, _, hEq => by
    simp only [stateAtAux] at hEq
    cases hst : stepTreeState YVar baseEnv0 d st c with
    | none => rw [hst] at hEq; nomatch hEq
    | some st1 =>
      rw [hst] at hEq
      have hm1 := stepTreeState_monotone_lists hst
      have hm2 := stateAtAux_monotone_lists (d + 1) st1 cs hEq
      exact ⟨fun k b hk => hm2.1 k b (hm1.1 k b hk),
             fun k1 x hk => hm2.2 k1 x (hm1.2 k1 x hk)⟩

theorem stateAt_append_monotone [HydraRule] {φ0 : ArithNNF} {YVar : Nat} {baseEnv0 : PA.Env}
    {p1 p2 : List Nat} {st2 : TreeState}
    (h2 : stateAt φ0 YVar baseEnv0 (p1 ++ p2) = some st2) :
    ∃ st1 : TreeState,
      stateAt φ0 YVar baseEnv0 p1 = some st1 ∧
      (∀ (k : Nat) (b : Bool), st1.bits[k]? = some b → st2.bits[k]? = some b) ∧
      (∀ (k1 : Nat) (x : Nat × ArithNNF × List (Nat × Nat)),
        st1.exPool[k1]? = some x → st2.exPool[k1]? = some x) := by
  unfold stateAt at h2 ⊢
  rw [stateAtAux_append] at h2
  cases h1 : stateAtAux YVar baseEnv0 0 (initTreeState φ0) p1 with
  | none => rw [h1] at h2; nomatch h2
  | some st1 =>
    rw [h1] at h2
    simp only [Nat.zero_add] at h2
    have hm := stateAtAux_monotone_lists p1.length st1 p2 h2
    exact ⟨st1, rfl, hm.1, hm.2⟩

/-! ## 3. Direction 1 (`pi11_soundness`): `n ∉ S_tree ∨ ∀¹ Y α^N(n, Y)` -/

def bitsMismatchForm (Y_c : SetCode) (bits : List Bool) : InfForm :=
  .ex0 (fun k =>
    match bits[k]? with
    | none     => .lit false
    | some bit => .atomP (!bit) Y_c (.num k))

def queueDisjForm (baseEnv0 : PA.Env) (env1_Y : CodeSetEnv)
    (queue : List (ArithNNF × List (Nat × Nat))) : InfForm :=
  .ex0 (fun idx =>
    match queue[idx]? with
    | none          => .lit false
    | some (ψ, loc) => evalArithNNF (applyLoc baseEnv0 loc) env1_Y ψ)

def exPoolDisjForm (baseEnv0 : PA.Env) (env1_Y : CodeSetEnv)
    (exPool : List (Nat × ArithNNF × List (Nat × Nat))) : InfForm :=
  .ex0 (fun k1 =>
    match exPool[k1]? with
    | none             => .lit false
    | some (z, A, loc) => evalArithNNF (applyLoc baseEnv0 loc) env1_Y (.ex0 z A))

def nodeInvForm (Y_c : SetCode) (baseEnv0 : PA.Env) (env1_Y : CodeSetEnv) (st : TreeState) : InfForm :=
  .or (bitsMismatchForm Y_c st.bits)
    (.or (queueDisjForm baseEnv0 env1_Y st.queue)
      (exPoolDisjForm baseEnv0 env1_Y st.exPool))

theorem RankLe_nodeInvForm {φ0 : ArithNNF} {d : Nat} {st : TreeState}
    (hInv : StateInv φ0 d st) (Y_c : SetCode) (baseEnv0 : PA.Env) (env1_Y : CodeSetEnv) :
    RankLe (nnfRank φ0 + 3) (nodeInvForm Y_c baseEnv0 env1_Y st) := by
  unfold nodeInvForm
  refine .or ?_ (.or ?_ ?_)
  · refine RankLe_mono (r1 := 1) (by omega) (.ex0 fun k => ?_)
    cases st.bits[k]? with
    | none => exact .lit 0 false
    | some _ => exact .atomP 0 _ _ _
  · refine .ex0 fun idx => ?_
    cases hq : st.queue[idx]? with
    | none => exact .lit _ false
    | some pair =>
      rcases pair with ⟨ψ, loc⟩
      exact RankLe_mono (hInv.queue_rank (ψ, loc) (List.mem_of_getElem? hq))
        (RankLe_evalArithNNF ψ _ env1_Y)
  · refine .ex0 fun k1 => ?_
    cases hex : st.exPool[k1]? with
    | none => exact .lit _ false
    | some tr =>
      rcases tr with ⟨z, A, loc⟩
      exact RankLe_mono (hInv.exPool_rank (z, A, loc) (List.mem_of_getElem? hex))
        (RankLe_evalArithNNF (.ex0 z A) _ env1_Y)

/-- Uniform child-invariant combiner: builds `(nodeInvForm Y_c baseEnv0 env1_Y st').neg :: Δ`
    from pointwise refutations of `st'.bits`, `st'.queue`, and `st'.exPool`! -/
private theorem prove_nodeInv_neg [HydraRule] (rules : OrdRules)
    {r d0 K : Nat} {Y_c : SetCode} {baseEnv0 : PA.Env} {env1_Y : CodeSetEnv}
    {st' : TreeState} {Δ : List InfForm}
    (hK : 2 ≤ K) (hd0 : 1 ≤ d0)
    (hneg_mem : (nodeInvForm Y_c baseEnv0 env1_Y st').neg ∈ Δ)
    (hBits : ∀ (k : Nat) (bit : Bool), st'.bits[k]? = some bit →
      InfProof r (towerOmega d0) K (.atomP bit Y_c (.num k) :: Δ))
    (hQueue : ∀ (idx : Nat) (ψ : ArithNNF) (loc : List (Nat × Nat)),
      st'.queue[idx]? = some (ψ, loc) →
      InfProof r (towerOmega d0) K ((evalArithNNF (applyLoc baseEnv0 loc) env1_Y ψ).neg :: Δ))
    (hExPool : ∀ (k1 : Nat) (z : Nat) (A : ArithNNF) (loc : List (Nat × Nat)),
      st'.exPool[k1]? = some (z, A, loc) →
      InfProof r (towerOmega d0) K ((evalArithNNF (applyLoc baseEnv0 loc) env1_Y (.ex0 z A)).neg :: Δ)) :
    InfProof r (towerOmega (d0 + 3)) K Δ := by
  have hShape : (nodeInvForm Y_c baseEnv0 env1_Y st').neg =
      .and (bitsMismatchForm Y_c st'.bits).neg
        (.and (queueDisjForm baseEnv0 env1_Y st'.queue).neg
          (exPoolDisjForm baseEnv0 env1_Y st'.exPool).neg) := rfl
  rw [hShape] at hneg_mem
  refine inf_and_tower rules (by omega) (by omega) hneg_mem ?_ ?_
  · refine inf_mono_tower rules (d1 := d0 + 1) (by omega) ?_
    refine inf_all0_tower rules (by omega) List.mem_cons_self (fun k => ?_)
    cases hk : st'.bits[k]? with
    | none =>
      have hl : ((match st'.bits[k]? with | none => InfForm.lit false | some bit => .atomP (!bit) Y_c (.num k)).neg) =
          .lit true := by simp [hk, InfForm.neg]
      rw [hl]; exact .axLit (hasOmega_towerOmega hd0) List.mem_cons_self
    | some bit =>
      have hl : ((match st'.bits[k]? with | none => InfForm.lit false | some bit => .atomP (!bit) Y_c (.num k)).neg) =
          .atomP bit Y_c (.num k) := by simp [hk, InfForm.neg]
      rw [hl]
      exact weaken_ctx rules (hBits k bit hk) (fun X hX => by
        rcases List.mem_cons.mp hX with rfl | hm
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))
  · refine inf_and_tower rules (by omega) (by omega) List.mem_cons_self ?_ ?_
    · refine inf_all0_tower rules (by omega) List.mem_cons_self (fun idx => ?_)
      cases hq : st'.queue[idx]? with
      | none =>
        have hl : ((match st'.queue[idx]? with | none => InfForm.lit false | some (ψ, loc) => evalArithNNF (applyLoc baseEnv0 loc) env1_Y ψ).neg) =
            .lit true := by simp [hq, InfForm.neg]
        rw [hl]; exact .axLit (hasOmega_towerOmega hd0) List.mem_cons_self
      | some pair =>
        rcases pair with ⟨ψ, loc⟩
        have hl : ((match st'.queue[idx]? with | none => InfForm.lit false | some (ψ, loc) => evalArithNNF (applyLoc baseEnv0 loc) env1_Y ψ).neg) =
            (evalArithNNF (applyLoc baseEnv0 loc) env1_Y ψ).neg := by simp [hq]
        rw [hl]
        exact weaken_ctx rules (hQueue idx ψ loc hq) (fun X hX => by
          rcases List.mem_cons.mp hX with rfl | hm
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)))
    · refine inf_all0_tower rules (by omega) List.mem_cons_self (fun k1 => ?_)
      cases hex : st'.exPool[k1]? with
      | none =>
        have hl : ((match st'.exPool[k1]? with | none => InfForm.lit false | some (z, A, loc) => evalArithNNF (applyLoc baseEnv0 loc) env1_Y (.ex0 z A)).neg) =
            .lit true := by simp [hex, InfForm.neg]
        rw [hl]; exact .axLit (hasOmega_towerOmega hd0) List.mem_cons_self
      | some tr =>
        rcases tr with ⟨z, A, loc⟩
        have hl : ((match st'.exPool[k1]? with | none => InfForm.lit false | some (z, A, loc) => evalArithNNF (applyLoc baseEnv0 loc) env1_Y (.ex0 z A)).neg) =
            (evalArithNNF (applyLoc baseEnv0 loc) env1_Y (.ex0 z A)).neg := by simp [hex]
        rw [hl]
        exact weaken_ctx rules (hExPool k1 z A loc hex) (fun X hX => by
          rcases List.mem_cons.mp hX with rfl | hm
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)))

private theorem pass_bits [HydraRule] (rules : OrdRules) {r d0 K : Nat} {Y_c : SetCode}
    {bits : List Bool} {Δ : List InfForm}
    (hK : 1 ≤ K) (hd0 : 2 ≤ d0) (hMem : bitsMismatchForm Y_c bits ∈ Δ) :
    ∀ (k : Nat) (bit : Bool), bits[k]? = some bit →
      InfProof r (towerOmega d0) K (.atomP bit Y_c (.num k) :: Δ) := by
  intro k bit hk
  refine inf_mono_tower rules (d1 := 2) hd0 ?_
  refine inf_ex0_tower rules (d := 1) k hK (List.mem_cons_of_mem _ hMem) ?_
  have hl : (match bits[k]? with | none => InfForm.lit false | some b => .atomP (!b) Y_c (.num k)) =
      .atomP (!bit) Y_c (.num k) := by simp [hk]
  rw [hl]
  cases bit with
  | false =>
    exact .axAtom (hasOmega_towerOmega (Nat.le_refl 1))
      List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
  | true =>
    exact .axAtom (hasOmega_towerOmega (Nat.le_refl 1))
      (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self

private theorem pass_queue_at [HydraRule] (rules : OrdRules) {r d0 rk K : Nat}
    {baseEnv0 : PA.Env} {env1_Y : CodeSetEnv}
    {q_old : List (ArithNNF × List (Nat × Nat))} {Δ : List InfForm}
    (hK : 1 ≤ K) (hd0 : 2 * rk + 2 ≤ d0)
    (hMem : queueDisjForm baseEnv0 env1_Y q_old ∈ Δ)
    {idx0 : Nat} {ψ : ArithNNF} {loc : List (Nat × Nat)}
    (hq0 : q_old[idx0]? = some (ψ, loc)) (hrk : nnfRank ψ ≤ rk) :
    InfProof r (towerOmega d0) K ((evalArithNNF (applyLoc baseEnv0 loc) env1_Y ψ).neg :: Δ) := by
  refine inf_mono_tower rules (d1 := 2 * rk + 2) hd0 ?_
  refine inf_ex0_tower rules (d := 2 * rk + 1) idx0 (by omega) (List.mem_cons_of_mem _ hMem) ?_
  have hl : (match q_old[idx0]? with | none => InfForm.lit false | some (p, l) => evalArithNNF (applyLoc baseEnv0 l) env1_Y p) =
      evalArithNNF (applyLoc baseEnv0 loc) env1_Y ψ := by simp [hq0]
  rw [hl]
  exact tautology rules (RankLe_mono hrk (RankLe_evalArithNNF ψ _ env1_Y)) hK
    (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self

private theorem pass_exPool_at [HydraRule] (rules : OrdRules) {r d0 rk K : Nat}
    {baseEnv0 : PA.Env} {env1_Y : CodeSetEnv}
    {ex_old : List (Nat × ArithNNF × List (Nat × Nat))} {Δ : List InfForm}
    (hK : 1 ≤ K) (hd0 : 2 * rk + 2 ≤ d0)
    (hMem : exPoolDisjForm baseEnv0 env1_Y ex_old ∈ Δ)
    {k1 : Nat} {z : Nat} {A : ArithNNF} {loc : List (Nat × Nat)}
    (hex0 : ex_old[k1]? = some (z, A, loc)) (hrk : nnfRank (.ex0 z A) ≤ rk) :
    InfProof r (towerOmega d0) K
      ((evalArithNNF (applyLoc baseEnv0 loc) env1_Y (.ex0 z A)).neg :: Δ) := by
  refine inf_mono_tower rules (d1 := 2 * rk + 2) hd0 ?_
  refine inf_ex0_tower rules (d := 2 * rk + 1) k1 (by omega) (List.mem_cons_of_mem _ hMem) ?_
  have hl : (match ex_old[k1]? with | none => InfForm.lit false | some (z', A', l') => evalArithNNF (applyLoc baseEnv0 l') env1_Y (.ex0 z' A')) =
      evalArithNNF (applyLoc baseEnv0 loc) env1_Y (.ex0 z A) := by simp [hex0]
  rw [hl]
  exact tautology rules (RankLe_mono hrk (RankLe_evalArithNNF (.ex0 z A) _ env1_Y)) hK
    (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self

private theorem getElem?_snoc_cases {α : Type} (xs : List α) (a : α) (i : Nat) {v : α}
    (h : (xs ++ [a])[i]? = some v) :
    (i < xs.length ∧ xs[i]? = some v) ∨ (i = xs.length ∧ v = a) := by
  by_cases hlt : i < xs.length
  · rw [List.getElem?_append_left hlt] at h
    exact .inl ⟨hlt, h⟩
  · rw [List.getElem?_append_right (by omega)] at h
    cases hi : i - xs.length with
    | zero =>
      rw [hi] at h; simp at h
      exact .inr ⟨by omega, h.symm⟩
    | succ k =>
      rw [hi] at h; simp at h

private theorem getElem?_snoc2_cases {α : Type} (xs : List α) (a b : α) (i : Nat) {v : α}
    (h : (xs ++ [a, b])[i]? = some v) :
    (i < xs.length ∧ xs[i]? = some v) ∨ (i = xs.length ∧ v = a) ∨ (i = xs.length + 1 ∧ v = b) := by
  by_cases hlt : i < xs.length
  · rw [List.getElem?_append_left hlt] at h
    exact .inl ⟨hlt, h⟩
  · rw [List.getElem?_append_right (by omega)] at h
    cases hi : i - xs.length with
    | zero =>
      rw [hi] at h; simp at h
      exact .inr (.inl ⟨by omega, h.symm⟩)
    | succ k =>
      cases k with
      | zero =>
        rw [hi] at h; simp at h
        exact .inr (.inr ⟨by omega, h.symm⟩)
      | succ k' =>
        rw [hi] at h; simp at h

/-- Direction 1 (`pi11_soundness`): for any `Y_c : SetCode`, derives
    `.atomP false S_tree (.num n) :: evalArithNNF baseEnv0 (env1.update YVar Y_c) (toArithNNF true α) :: Γ`
    whenever `.guardN false (stg S_tree) ∈ Γ`! -/
theorem pi11_soundness [HydraRule] (rules : OrdRules)
    (α : L2.Form) (xVar YVar n : Nat)
    (ρ : List (Nat × Nat)) (σ : List (Nat × SetCode))
    (env1 : CodeSetEnv) (Y_c : SetCode)
    (hSetLookup : ∀ Z ∈ α.freeSetVars, Z ≠ YVar → lookupSetOpt σ Z = some (env1 Z))
    {r K : Nat} (hK : 4 ≤ K)
    (hr : l2Rank α + 6 < r)
    {Γ : List InfForm}
    (hStgTree : InfForm.guardN false (stg (.pi11 α xVar YVar ρ σ)) ∈ Γ) :
    let S_tree := SetCode.pi11 α xVar YVar ρ σ
    let baseEnv0 := (lookupNum ρ).update xVar n
    let env1_Y := env1.update YVar Y_c
    let φ0 := toArithNNF true α
    InfProof r (towerOmega (2 * l2Rank α + 22)) K
      (.atomP false S_tree (.num n) :: evalArithNNF baseEnv0 env1_Y φ0 :: Γ) := by
  intro S_tree baseEnv0 env1_Y φ0
  let rk0 := nnfRank φ0
  have hrk0_le : rk0 ≤ l2Rank α := nnfRank_toArithNNF α true
  let rG := rk0 + 3
  let G : Elem → InfForm := fun e =>
    match e with
    | .num m => if m = n then evalArithNNF baseEnv0 env1_Y φ0 else .lit true
    | .node m path =>
      if m = n then
        match stateAt φ0 YVar baseEnv0 path with
        | none => .lit true
        | some st => nodeInvForm Y_c baseEnv0 env1_Y st
      else .lit true
  have hG_rank : ∀ e : Elem, RankLe rG (G e) := by
    intro e
    cases e with
    | num m =>
      dsimp only [G]
      by_cases hmn : m = n
      · simp only [hmn, ↓reduceIte]
        exact RankLe_mono (by omega) (RankLe_evalArithNNF φ0 baseEnv0 env1_Y)
      · simp only [hmn, ↓reduceIte]; exact .lit rG true
    | node m path =>
      dsimp only [G]
      by_cases hmn : m = n
      · simp only [hmn, ↓reduceIte]
        cases hst : stateAt φ0 YVar baseEnv0 path with
        | none => exact .lit rG true
        | some st => exact RankLe_nodeInvForm (stateAt_inv hst) Y_c baseEnv0 env1_Y
      · simp only [hmn, ↓reduceIte]; exact .lit rG true
  have hr_cut : uRank S_tree + rG < r := by
    change 2 + (rk0 + 3) < r
    omega
  let d_step := 2 * rk0 + 18
  have h_om := omega_elim_single rules (S := S_tree) (e := .num n) (G := G)
    (r := r) (rG := rG) (d_step := d_step) (K := K) (Γ := Γ)
    (by omega) hr_cut hG_rank ?_ hStgTree
  · have hGn_eq : G (.num n) = evalArithNNF baseEnv0 env1_Y φ0 := by simp [G]
    rw [hGn_eq] at h_om
    exact inf_mono_tower rules (d1 := d_step + 2) (by omega) h_om
  · -- Prove `hStep` of `omega_elim_single`: `G` is progressive for `S_tree`!
    intro e' K' hK'
    have hK4' : 4 ≤ K' := Nat.le_trans hK hK'
    cases e' with
    | num m =>
      by_cases hmn : m = n
      · subst hmn
        have hGn : G (.num m) = evalArithNNF baseEnv0 env1_Y φ0 := by simp [G]
        have hUnf : (substPosP S_tree G (unfoldSetCode S_tree (.num m))).neg =
            (nodeInvForm Y_c baseEnv0 env1_Y (initTreeState φ0)).neg := by
          change (if S_tree = S_tree then G (.node m []) else .atomP true S_tree (.node m [])).neg = _
          simp [G, stateAt, stateAtAux]
        rw [hUnf, hGn]
        refine inf_mono_tower rules (d1 := 2 * rk0 + 5) (by omega) ?_
        refine prove_nodeInv_neg rules (d0 := 2 * rk0 + 2) (by omega) (by omega) List.mem_cons_self
          (fun k bit hk => by simp [initTreeState] at hk)
          (fun idx ψ loc hq => ?_)
          (fun k1 z A loc hex => by simp [initTreeState] at hex)
        have hq0 : idx = 0 ∧ ψ = φ0 ∧ loc = [] := by
          cases idx with
          | zero => simp [initTreeState] at hq; exact ⟨rfl, hq.1.symm, hq.2⟩
          | succ j => simp [initTreeState] at hq
        rcases hq0 with ⟨rfl, rfl, rfl⟩
        exact inf_mono_tower rules (d1 := 2 * rk0 + 1) (by omega)
          (tautology rules (RankLe_evalArithNNF φ0 baseEnv0 env1_Y) (by omega)
            List.mem_cons_self
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      · have hGm : G (.num m) = .lit true := by simp [G, hmn]
        rw [hGm]
        exact .axLit (hasOmega_towerOmega (by omega)) (List.mem_cons_of_mem _ List.mem_cons_self)
    | node m path =>
      by_cases hmn : m = n
      · subst hmn
        cases hst : stateAt φ0 YVar baseEnv0 path with
        | none =>
          have hGm : G (.node m path) = .lit true := by simp [G, hst]
          rw [hGm]
          exact .axLit (hasOmega_towerOmega (by omega)) (List.mem_cons_of_mem _ List.mem_cons_self)
        | some st =>
          have hInv : StateInv φ0 path.length st := stateAt_inv hst
          have hGm : G (.node m path) = nodeInvForm Y_c baseEnv0 env1_Y st := by simp [G, hst]
          rw [hGm]
          -- Unpack `nodeInvForm = .or bitsMismatch (.or queueDisj exPoolDisj)` in the sequent!
          refine inf_or_tower rules (by omega) (List.mem_cons_of_mem _ List.mem_cons_self) ?_
          refine inf_or_tower rules (by omega) (List.mem_cons_of_mem _ List.mem_cons_self) ?_
          -- Context now has: `queueDisj :: exPoolDisj :: bitsMismatch :: or :: U_neg :: nodeInv :: Γ`!
          let U_neg := (substPosP S_tree G (unfoldSetCode S_tree (.node m path))).neg
          let Δ_base := queueDisjForm baseEnv0 env1_Y st.queue ::
            exPoolDisjForm baseEnv0 env1_Y st.exPool ::
            bitsMismatchForm Y_c st.bits ::
            InfForm.or (queueDisjForm baseEnv0 env1_Y st.queue)
              (exPoolDisjForm baseEnv0 env1_Y st.exPool) ::
            U_neg ::
            nodeInvForm Y_c baseEnv0 env1_Y st :: Γ
          have hQ_mem : queueDisjForm baseEnv0 env1_Y st.queue ∈ Δ_base := List.mem_cons_self
          have hE_mem : exPoolDisjForm baseEnv0 env1_Y st.exPool ∈ Δ_base :=
            List.mem_cons_of_mem _ List.mem_cons_self
          have hB_mem : bitsMismatchForm Y_c st.bits ∈ Δ_base :=
            List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
          have hU_mem : U_neg ∈ Δ_base :=
            List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
          change InfProof r (towerOmega (d_step - 1 - 1)) K' Δ_base
          -- Helper connecting `G (.node m (path ++ [c]))` to `nodeInvForm`!
          have hChildG : ∀ (c : Nat) {st' : TreeState},
              stepTreeState YVar baseEnv0 path.length st c = some st' →
              G (.node m (path ++ [c])) = nodeInvForm Y_c baseEnv0 env1_Y st' := by
            intro c st' hstep_c
            have hsnoc : stateAt φ0 YVar baseEnv0 (path ++ [c]) = some st' := by
              rw [stateAt_snoc, hst]; exact hstep_c
            simp [G, hsnoc]
          let d0 := 2 * rk0 + 5
          -- Split on the 3 phase branches of `unfoldTreeNode` (`path.length % 4`)!
          by_cases hd4_0 : path.length % 4 == 0
          · -- Phase `d % 4 == 0`: extend `st.bits` by `false` (`c = 0`) or `true` (`c = 1`)!
            have hStep0 : stepTreeState YVar baseEnv0 path.length st 0 =
                some { st with bits := st.bits ++ [false] } := by
              simp [stepTreeState, hd4_0]
            have hStep1 : stepTreeState YVar baseEnv0 path.length st 1 =
                some { st with bits := st.bits ++ [true] } := by
              simp [stepTreeState, hd4_0]
            have hU_eq : U_neg =
                .or (nodeInvForm Y_c baseEnv0 env1_Y { st with bits := st.bits ++ [false] }).neg
                    (nodeInvForm Y_c baseEnv0 env1_Y { st with bits := st.bits ++ [true] }).neg := by
              have hu : unfoldSetCode S_tree (.node m path) =
                  .and (.atomP true S_tree (.node m (path ++ [0])))
                       (.atomP true S_tree (.node m (path ++ [1]))) := by
                simp [S_tree, unfoldSetCode, unfoldTreeNode, baseEnv0, φ0, hst, hd4_0]
              simp only [U_neg, hu, substPosP, ↓reduceIte, InfForm.neg, hChildG 0 hStep0, hChildG 1 hStep1]
            rw [hU_eq] at hU_mem
            refine inf_or_tower rules (by omega) hU_mem ?_
            -- Cut on `.atomP true Y_c (.num st.bits.length)` (`RankLe 0 < r`)!
            refine inf_mono_tower rules (d1 := (d0 + 3) + 1) (by omega) ?_
            refine inf_cut_tower rules (r' := 0) (by omega) (by omega) (by omega)
              (.atomP 0 true Y_c (.num st.bits.length)) ?_ ?_
            · -- Branch `k ∈ Y_c` (`.atomP true Y_c (.num k)` in context): refute `c = 0` (`bits ++ [false]`)!
              refine prove_nodeInv_neg rules (d0 := d0) (by omega) (by omega)
                (List.mem_cons_of_mem _ List.mem_cons_self)
                (fun k bit hk => ?_)
                (fun idx ψ loc hq =>
                  pass_queue_at rules (by omega) (by omega)
                    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hQ_mem)))
                    hq (hInv.queue_rank (ψ, loc) (List.mem_of_getElem? hq)))
                (fun k1 z A loc hex =>
                  pass_exPool_at rules (by omega) (by omega)
                    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hE_mem)))
                    hex (hInv.exPool_rank (z, A, loc) (List.mem_of_getElem? hex)))
              rcases getElem?_snoc_cases st.bits false k hk with ⟨_, hk0⟩ | ⟨rfl, rfl⟩
              · exact pass_bits rules (by omega) (by omega)
                  (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hB_mem)))
                  k bit hk0
              · exact .axAtom (hasOmega_towerOmega (by omega))
                  (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
            · -- Branch `k ∉ Y_c` (`.atomP false Y_c (.num k)` in context): refute `c = 1` (`bits ++ [true]`)!
              refine prove_nodeInv_neg rules (d0 := d0) (by omega) (by omega)
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
                (fun k bit hk => ?_)
                (fun idx ψ loc hq =>
                  pass_queue_at rules (by omega) (by omega)
                    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hQ_mem)))
                    hq (hInv.queue_rank (ψ, loc) (List.mem_of_getElem? hq)))
                (fun k1 z A loc hex =>
                  pass_exPool_at rules (by omega) (by omega)
                    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hE_mem)))
                    hex (hInv.exPool_rank (z, A, loc) (List.mem_of_getElem? hex)))
              rcases getElem?_snoc_cases st.bits true k hk with ⟨_, hk0⟩ | ⟨rfl, rfl⟩
              · exact pass_bits rules (by omega) (by omega)
                  (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hB_mem)))
                  k bit hk0
              · exact .axAtom (hasOmega_towerOmega (by omega))
                  List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
          · by_cases hd4_2 : path.length % 4 == 2
            · -- Phase `d % 4 == 2`: check `st.exPool[kw.1]?`!
              let kw := nUnpair (nUnpair (path.length / 4)).1
              cases hex_kw : st.exPool[kw.1]? with
              | none =>
                have hStep0 : stepTreeState YVar baseEnv0 path.length st 0 = some st := by
                  simp [stepTreeState, hd4_0, hd4_2, kw, hex_kw]
                have hU_eq : U_neg = (nodeInvForm Y_c baseEnv0 env1_Y st).neg := by
                  have hu : unfoldSetCode S_tree (.node m path) =
                      .atomP true S_tree (.node m (path ++ [0])) := by
                    simp [S_tree, unfoldSetCode, unfoldTreeNode, baseEnv0, φ0, hst, hd4_0, hd4_2, kw, hex_kw]
                  simp only [U_neg, hu, substPosP, ↓reduceIte, hChildG 0 hStep0]
                rw [hU_eq] at hU_mem
                refine inf_mono_tower rules (d1 := d0 + 3) (by omega) ?_
                exact prove_nodeInv_neg rules (d0 := d0) (by omega) (by omega) hU_mem
                  (pass_bits rules (by omega) (by omega) hB_mem)
                  (fun idx ψ loc hq => pass_queue_at rules (by omega) (by omega) hQ_mem hq
                    (hInv.queue_rank (ψ, loc) (List.mem_of_getElem? hq)))
                  (fun k1 z A loc hex => pass_exPool_at rules (by omega) (by omega) hE_mem hex
                    (hInv.exPool_rank (z, A, loc) (List.mem_of_getElem? hex)))
              | some triple =>
                rcases triple with ⟨z, A, loc⟩
                let st' : TreeState := { st with queue := st.queue ++ [(A, (z, kw.2) :: loc)] }
                have hStep0 : stepTreeState YVar baseEnv0 path.length st 0 = some st' := by
                  simp [stepTreeState, hd4_0, hd4_2, kw, hex_kw, st']
                have hU_eq : U_neg =
                    .or (.guardN false kw.2) (nodeInvForm Y_c baseEnv0 env1_Y st').neg := by
                  have hu : unfoldSetCode S_tree (.node m path) =
                      .and (.guardN true kw.2) (.atomP true S_tree (.node m (path ++ [0]))) := by
                    simp [S_tree, unfoldSetCode, unfoldTreeNode, baseEnv0, φ0, hst, hd4_0, hd4_2, kw, hex_kw]
                  simp only [U_neg, hu, substPosP, ↓reduceIte, InfForm.neg, Bool.not_true, hChildG 0 hStep0]
                rw [hU_eq] at hU_mem
                refine inf_or_tower rules (by omega) hU_mem ?_
                refine inf_mono_tower rules (d1 := d0 + 3) (by omega) ?_
                refine prove_nodeInv_neg rules (d0 := d0) (by omega) (by omega)
                  (List.mem_cons_of_mem _ List.mem_cons_self)
                  (pass_bits rules (by omega) (by omega)
                    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hB_mem)))
                  (fun idx ψ loc' hq => ?_)
                  (fun k1 z' A' loc' hex =>
                    pass_exPool_at rules (by omega) (by omega)
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hE_mem))
                      hex (hInv.exPool_rank (z', A', loc') (List.mem_of_getElem? hex)))
                rcases getElem?_snoc_cases st.queue (A, (z, kw.2) :: loc) idx hq with
                  ⟨_, hq0⟩ | ⟨rfl, hEq_pair⟩
                · exact pass_queue_at rules (by omega) (by omega)
                    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hQ_mem))
                    hq0 (hInv.queue_rank (ψ, loc') (List.mem_of_getElem? hq0))
                · injection hEq_pair with hψ hloc
                  subst ψ; subst loc'
                  -- Instantiate `exPoolDisj` at `kw.1` AND `.ex0 z A` at `kw.2`!
                  have hrk_ex := hInv.exPool_rank (z, A, loc) (List.mem_of_getElem? hex_kw)
                  have hrk_A : nnfRank A ≤ rk0 := by
                    change nnfRank A + 2 ≤ rk0 at hrk_ex; omega
                  refine inf_mono_tower rules (d1 := 2 * rk0 + 4) (by omega) ?_
                  refine inf_ex0_tower rules (d := 2 * rk0 + 3) kw.1 (by omega)
                    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hE_mem))) ?_
                  simp only [hex_kw, evalArithNNF]
                  refine inf_ex0_tower rules (d := 2 * rk0 + 2) kw.2 (by omega) List.mem_cons_self ?_
                  refine inf_and_tower rules (d := 2 * rk0 + 1) (by omega) (by omega) List.mem_cons_self ?_ ?_
                  · exact .axN (hasOmega_towerOmega (by omega)) List.mem_cons_self
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
                  · exact tautology rules
                      (RankLe_mono hrk_A (RankLe_evalArithNNF A _ env1_Y)) (by omega)
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                        (List.mem_cons_of_mem _ List.mem_cons_self)))
                      List.mem_cons_self
            · -- Phase `d % 4 ∈ {1, 3}`: pop front of `st.queue`!
              cases hq_st : st.queue with
              | nil =>
                have hStep0 : stepTreeState YVar baseEnv0 path.length st 0 = some st := by
                  simp [stepTreeState, hd4_0, hd4_2, hq_st]
                have hU_eq : U_neg = (nodeInvForm Y_c baseEnv0 env1_Y st).neg := by
                  have hu : unfoldSetCode S_tree (.node m path) =
                      .atomP true S_tree (.node m (path ++ [0])) := by
                    simp [S_tree, unfoldSetCode, unfoldTreeNode, baseEnv0, φ0, hst, hd4_0, hd4_2, hq_st]
                  simp only [U_neg, hu, substPosP, ↓reduceIte, hChildG 0 hStep0]
                rw [hU_eq] at hU_mem
                refine inf_mono_tower rules (d1 := d0 + 3) (by omega) ?_
                exact prove_nodeInv_neg rules (d0 := d0) (by omega) (by omega) hU_mem
                  (pass_bits rules (by omega) (by omega) hB_mem)
                  (fun idx _ _ hq => by simp [hq_st] at hq)
                  (fun k1 z A loc hex => pass_exPool_at rules (by omega) (by omega) hE_mem hex
                    (hInv.exPool_rank (z, A, loc) (List.mem_of_getElem? hex)))
              | cons head rest =>
                rcases head with ⟨φ, loc⟩
                have h_rest_get : ∀ idx ψ loc', rest[idx]? = some (ψ, loc') →
                    st.queue[idx + 1]? = some (ψ, loc') := by
                  intro idx ψ loc' hr; simp [hq_st, hr]
                have h_head_get : st.queue[0]? = some (φ, loc) := by simp [hq_st]
                have h_head_rk : nnfRank φ ≤ rk0 :=
                  hInv.queue_rank (φ, loc) (hq_st ▸ List.mem_cons_self)
                have h_head_sv : ∀ Z ∈ nnfFreeSetVars φ, Z ∈ nnfFreeSetVars φ0 :=
                  hInv.queue_setV (φ, loc) (hq_st ▸ List.mem_cons_self)
                cases φ with
                | eq pos t u =>
                  let env_l := applyLoc baseEnv0 loc
                  let b := if pos then decide (t.eval env_l = u.eval env_l)
                           else !decide (t.eval env_l = u.eval env_l)
                  let st' : TreeState := { st with queue := rest }
                  have hStep0 : stepTreeState YVar baseEnv0 path.length st 0 = some st' := by
                    simp [stepTreeState, hd4_0, hd4_2, hq_st, st']
                  have hU_eq : U_neg = .and (.lit (!b)) (nodeInvForm Y_c baseEnv0 env1_Y st').neg := by
                    have hu : unfoldSetCode S_tree (.node m path) =
                        .or (.lit b) (.atomP true S_tree (.node m (path ++ [0]))) := by
                      simp [S_tree, unfoldSetCode, unfoldTreeNode, baseEnv0, φ0, hst, hd4_0, hd4_2, hq_st, env_l, b]
                    simp only [U_neg, hu, substPosP, ↓reduceIte, InfForm.neg, hChildG 0 hStep0]
                  rw [hU_eq] at hU_mem
                  by_cases hb : b = true
                  · -- `evalArithNNF = .lit true`, so `queueDisj` at `0` closes immediately!
                    refine inf_ex0_tower rules 0 (by omega) hQ_mem ?_
                    simp only [h_head_get, evalArithNNF]
                    change InfProof r _ K' (.lit b :: _)
                    rw [hb]
                    exact .axLit (hasOmega_towerOmega (by omega)) List.mem_cons_self
                  · have hnb : (!b) = true := by rw [Bool.eq_false_iff.mpr hb]; rfl
                    rw [hnb] at hU_mem
                    refine inf_mono_tower rules (d1 := (d0 + 3) + 1) (by omega) ?_
                    refine inf_and_tower rules (d := d0 + 3) (by omega) (by omega) hU_mem ?_ ?_
                    · exact .axLit (hasOmega_towerOmega (by omega)) List.mem_cons_self
                    · exact prove_nodeInv_neg rules (d0 := d0) (by omega) (by omega) List.mem_cons_self
                        (pass_bits rules (by omega) (by omega) (List.mem_cons_of_mem _ hB_mem))
                        (fun idx ψ loc' hq =>
                          pass_queue_at rules (by omega) (by omega) (List.mem_cons_of_mem _ hQ_mem)
                            (h_rest_get idx ψ loc' hq)
                            (hInv.queue_rank (ψ, loc') (hq_st ▸ List.mem_cons_of_mem _ (List.mem_of_getElem? hq))))
                        (fun k1 z A loc' hex =>
                          pass_exPool_at rules (by omega) (by omega) (List.mem_cons_of_mem _ hE_mem) hex
                            (hInv.exPool_rank (z, A, loc') (List.mem_of_getElem? hex)))
                | lt pos t u =>
                  let env_l := applyLoc baseEnv0 loc
                  let b := if pos then decide (t.eval env_l < u.eval env_l)
                           else !decide (t.eval env_l < u.eval env_l)
                  let st' : TreeState := { st with queue := rest }
                  have hStep0 : stepTreeState YVar baseEnv0 path.length st 0 = some st' := by
                    simp [stepTreeState, hd4_0, hd4_2, hq_st, st']
                  have hU_eq : U_neg = .and (.lit (!b)) (nodeInvForm Y_c baseEnv0 env1_Y st').neg := by
                    have hu : unfoldSetCode S_tree (.node m path) =
                        .or (.lit b) (.atomP true S_tree (.node m (path ++ [0]))) := by
                      simp [S_tree, unfoldSetCode, unfoldTreeNode, baseEnv0, φ0, hst, hd4_0, hd4_2, hq_st, env_l, b]
                    simp only [U_neg, hu, substPosP, ↓reduceIte, InfForm.neg, hChildG 0 hStep0]
                  rw [hU_eq] at hU_mem
                  by_cases hb : b = true
                  · refine inf_ex0_tower rules 0 (by omega) hQ_mem ?_
                    simp only [h_head_get, evalArithNNF]
                    change InfProof r _ K' (.lit b :: _)
                    rw [hb]
                    exact .axLit (hasOmega_towerOmega (by omega)) List.mem_cons_self
                  · have hnb : (!b) = true := by rw [Bool.eq_false_iff.mpr hb]; rfl
                    rw [hnb] at hU_mem
                    refine inf_mono_tower rules (d1 := (d0 + 3) + 1) (by omega) ?_
                    refine inf_and_tower rules (d := d0 + 3) (by omega) (by omega) hU_mem ?_ ?_
                    · exact .axLit (hasOmega_towerOmega (by omega)) List.mem_cons_self
                    · exact prove_nodeInv_neg rules (d0 := d0) (by omega) (by omega) List.mem_cons_self
                        (pass_bits rules (by omega) (by omega) (List.mem_cons_of_mem _ hB_mem))
                        (fun idx ψ loc' hq =>
                          pass_queue_at rules (by omega) (by omega) (List.mem_cons_of_mem _ hQ_mem)
                            (h_rest_get idx ψ loc' hq)
                            (hInv.queue_rank (ψ, loc') (hq_st ▸ List.mem_cons_of_mem _ (List.mem_of_getElem? hq))))
                        (fun k1 z A loc' hex =>
                          pass_exPool_at rules (by omega) (by omega) (List.mem_cons_of_mem _ hE_mem) hex
                            (hInv.exPool_rank (z, A, loc') (List.mem_of_getElem? hex)))
                | mem pos t Z =>
                  let env_l := applyLoc baseEnv0 loc
                  let mv := t.eval env_l
                  by_cases hZY : Z == YVar
                  · have hZY_eq : Z = YVar := beq_iff_eq.mp hZY
                    cases hbit_mv : st.bits[mv]? with
                    | some bit =>
                      let b := if pos then bit else !bit
                      let st' : TreeState := { st with queue := rest }
                      have hStep0 : stepTreeState YVar baseEnv0 path.length st 0 = some st' := by
                        simp [stepTreeState, hd4_0, hd4_2, hq_st, hZY, env_l, mv, hbit_mv, st']
                      have hU_eq : U_neg = .and (.lit (!b)) (nodeInvForm Y_c baseEnv0 env1_Y st').neg := by
                        have hu : unfoldSetCode S_tree (.node m path) =
                            .or (.lit b) (.atomP true S_tree (.node m (path ++ [0]))) := by
                          simp [S_tree, unfoldSetCode, unfoldTreeNode, baseEnv0, φ0, hst, hd4_0, hd4_2, hq_st, hZY, env_l, mv, hbit_mv, b]
                        simp only [U_neg, hu, substPosP, ↓reduceIte, InfForm.neg, hChildG 0 hStep0]
                      rw [hU_eq] at hU_mem
                      by_cases hb : b = true
                      · -- `pos = bit`, so `queueDisj` at `0` (`.atomP pos Y_c (.num mv)`) clashes with `bitsMismatch` at `mv` (`.atomP (!bit) Y_c (.num mv)`)!
                        refine inf_ex0_tower rules 0 (by omega) hQ_mem ?_
                        refine inf_ex0_tower rules mv (by omega) (List.mem_cons_of_mem _ hB_mem) ?_
                        simp only [hbit_mv, h_head_get, evalArithNNF, hZY_eq, env1_Y, CodeSetEnv.update, ↓reduceIte]
                        cases pos <;> cases bit <;> simp [b] at hb
                        · exact .axAtom (hasOmega_towerOmega (by omega))
                            List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
                        · exact .axAtom (hasOmega_towerOmega (by omega))
                            (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
                      · have hnb : (!b) = true := by rw [Bool.eq_false_iff.mpr hb]; rfl
                        rw [hnb] at hU_mem
                        refine inf_mono_tower rules (d1 := (d0 + 3) + 1) (by omega) ?_
                        refine inf_and_tower rules (d := d0 + 3) (by omega) (by omega) hU_mem ?_ ?_
                        · exact .axLit (hasOmega_towerOmega (by omega)) List.mem_cons_self
                        · exact prove_nodeInv_neg rules (d0 := d0) (by omega) (by omega) List.mem_cons_self
                            (pass_bits rules (by omega) (by omega) (List.mem_cons_of_mem _ hB_mem))
                            (fun idx ψ loc' hq =>
                              pass_queue_at rules (by omega) (by omega) (List.mem_cons_of_mem _ hQ_mem)
                                (h_rest_get idx ψ loc' hq)
                                (hInv.queue_rank (ψ, loc') (hq_st ▸ List.mem_cons_of_mem _ (List.mem_of_getElem? hq))))
                            (fun k1 z A loc' hex =>
                              pass_exPool_at rules (by omega) (by omega) (List.mem_cons_of_mem _ hE_mem) hex
                                (hInv.exPool_rank (z, A, loc') (List.mem_of_getElem? hex)))
                    | none =>
                      let st' : TreeState := { st with queue := rest ++ [(.mem pos t Z, loc)] }
                      have hStep0 : stepTreeState YVar baseEnv0 path.length st 0 = some st' := by
                        simp [stepTreeState, hd4_0, hd4_2, hq_st, hZY, env_l, mv, hbit_mv, st']
                      have hU_eq : U_neg = (nodeInvForm Y_c baseEnv0 env1_Y st').neg := by
                        have hu : unfoldSetCode S_tree (.node m path) =
                            .atomP true S_tree (.node m (path ++ [0])) := by
                          simp [S_tree, unfoldSetCode, unfoldTreeNode, baseEnv0, φ0, hst, hd4_0, hd4_2, hq_st, hZY, env_l, mv, hbit_mv]
                        simp only [U_neg, hu, substPosP, ↓reduceIte, hChildG 0 hStep0]
                      rw [hU_eq] at hU_mem
                      refine inf_mono_tower rules (d1 := d0 + 3) (by omega) ?_
                      refine prove_nodeInv_neg rules (d0 := d0) (by omega) (by omega) hU_mem
                        (pass_bits rules (by omega) (by omega) hB_mem)
                        (fun idx ψ loc' hq => ?_)
                        (fun k1 z A loc' hex =>
                          pass_exPool_at rules (by omega) (by omega) hE_mem hex
                            (hInv.exPool_rank (z, A, loc') (List.mem_of_getElem? hex)))
                      rcases getElem?_snoc_cases rest (.mem pos t Z, loc) idx hq with
                        ⟨_, hq0⟩ | ⟨_, hEq_pair⟩
                      · exact pass_queue_at rules (by omega) (by omega) hQ_mem
                          (h_rest_get idx ψ loc' hq0)
                          (hInv.queue_rank (ψ, loc') (hq_st ▸ List.mem_cons_of_mem _ (List.mem_of_getElem? hq0)))
                      · injection hEq_pair with hψ hloc
                        subst ψ; subst loc'
                        exact pass_queue_at rules (rk := rk0) (by omega) (by omega) hQ_mem h_head_get h_head_rk
                  · -- `Z ≠ YVar`: `evalSetAtom σ pos Z mv = .atomP pos (env1_Y Z) (.num mv)`!
                    have hZY_ne : Z ≠ YVar := fun h => hZY (beq_iff_eq.mpr h)
                    have hZ_in_α : Z ∈ α.freeSetVars :=
                      nnfFreeSetVars_toArithNNF α true Z (h_head_sv Z (by simp [nnfFreeSetVars]))
                    have hσ_Z : lookupSetOpt σ Z = some (env1 Z) := hSetLookup Z hZ_in_α hZY_ne
                    have hnot_ment : ¬ MentionsSet S_tree (evalSetAtom σ pos Z mv) :=
                      evalSetAtom_not_mentions (by simp [S_tree, stg]) pos Z mv
                    let st' : TreeState := { st with queue := rest }
                    have hStep0 : stepTreeState YVar baseEnv0 path.length st 0 = some st' := by
                      simp [stepTreeState, hd4_0, hd4_2, hq_st, hZY, st']
                    have hAtom_eq : evalSetAtom σ pos Z mv =
                        evalArithNNF (applyLoc baseEnv0 loc) env1_Y (.mem pos t Z) := by
                      simp [evalSetAtom, hσ_Z, evalArithNNF, env1_Y, CodeSetEnv.update, hZY_ne, env_l, mv]
                    have hU_eq : U_neg =
                        .and (evalArithNNF (applyLoc baseEnv0 loc) env1_Y (.mem pos t Z)).neg
                             (nodeInvForm Y_c baseEnv0 env1_Y st').neg := by
                      have hu : unfoldSetCode S_tree (.node m path) =
                          .or (evalSetAtom σ pos Z mv) (.atomP true S_tree (.node m (path ++ [0]))) := by
                        simp [S_tree, unfoldSetCode, unfoldTreeNode, baseEnv0, φ0, hst, hd4_0, hd4_2, hq_st, hZY, env_l, mv]
                      change (substPosP S_tree G (unfoldSetCode S_tree (.node m path))).neg = _
                      rw [hu]
                      change (InfForm.or (substPosP S_tree G (evalSetAtom σ pos Z mv))
                        (substPosP S_tree G (.atomP true S_tree (.node m (path ++ [0]))))).neg = _
                      rw [substPosP_id_of_not_mentions hnot_ment]
                      simp only [substPosP, ↓reduceIte, InfForm.neg, hAtom_eq, hChildG 0 hStep0]
                    rw [hU_eq] at hU_mem
                    refine inf_mono_tower rules (d1 := (d0 + 3) + 1) (by omega) ?_
                    refine inf_and_tower rules (d := d0 + 3) (by omega) (by omega) hU_mem ?_ ?_
                    · refine inf_mono_tower rules (d1 := d0) (d2 := d0 + 3) (by omega) ?_
                      exact pass_queue_at rules (rk := rk0) (by omega) (by omega) hQ_mem h_head_get h_head_rk
                    · exact prove_nodeInv_neg rules (d0 := d0) (by omega) (by omega) List.mem_cons_self
                        (pass_bits rules (by omega) (by omega) (List.mem_cons_of_mem _ hB_mem))
                        (fun idx ψ loc' hq =>
                          pass_queue_at rules (by omega) (by omega) (List.mem_cons_of_mem _ hQ_mem)
                            (h_rest_get idx ψ loc' hq)
                            (hInv.queue_rank (ψ, loc') (hq_st ▸ List.mem_cons_of_mem _ (List.mem_of_getElem? hq))))
                        (fun k1 z A loc' hex =>
                          pass_exPool_at rules (by omega) (by omega) (List.mem_cons_of_mem _ hE_mem) hex
                            (hInv.exPool_rank (z, A, loc') (List.mem_of_getElem? hex)))
                | or A B =>
                  let st' : TreeState := { st with queue := rest ++ [(A, loc), (B, loc)] }
                  have hStep0 : stepTreeState YVar baseEnv0 path.length st 0 = some st' := by
                    simp [stepTreeState, hd4_0, hd4_2, hq_st, st']
                  have hU_eq : U_neg = (nodeInvForm Y_c baseEnv0 env1_Y st').neg := by
                    have hu : unfoldSetCode S_tree (.node m path) =
                        .atomP true S_tree (.node m (path ++ [0])) := by
                      simp [S_tree, unfoldSetCode, unfoldTreeNode, baseEnv0, φ0, hst, hd4_0, hd4_2, hq_st]
                    simp only [U_neg, hu, substPosP, ↓reduceIte, hChildG 0 hStep0]
                  rw [hU_eq] at hU_mem
                  have hrk_A : nnfRank A ≤ rk0 := by
                    change max (nnfRank A) (nnfRank B) + 1 ≤ rk0 at h_head_rk; omega
                  have hrk_B : nnfRank B ≤ rk0 := by
                    change max (nnfRank A) (nnfRank B) + 1 ≤ rk0 at h_head_rk; omega
                  -- Instantiate `queueDisj` at `0` and unpack `.or E_A E_B` FIRST!
                  refine inf_mono_tower rules (d1 := (d0 + 3) + 2) (by omega) ?_
                  refine inf_ex0_tower rules (d := (d0 + 3) + 1) 0 (by omega) hQ_mem ?_
                  simp only [h_head_get, evalArithNNF]
                  refine inf_or_tower rules (d := d0 + 3) (by omega) List.mem_cons_self ?_
                  refine prove_nodeInv_neg rules (d0 := d0) (by omega) (by omega)
                    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hU_mem)))
                    (pass_bits rules (by omega) (by omega)
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hB_mem))))
                    (fun idx ψ loc' hq => ?_)
                    (fun k1 z C loc' hex =>
                      pass_exPool_at rules (by omega) (by omega)
                        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hE_mem)))
                        hex (hInv.exPool_rank (z, C, loc') (List.mem_of_getElem? hex)))
                  rcases getElem?_snoc2_cases rest (A, loc) (B, loc) idx hq with
                    ⟨_, hq0⟩ | ⟨_, hEqA⟩ | ⟨_, hEqB⟩
                  · exact pass_queue_at rules (by omega) (by omega)
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hQ_mem)))
                      (h_rest_get idx ψ loc' hq0)
                      (hInv.queue_rank (ψ, loc') (hq_st ▸ List.mem_cons_of_mem _ (List.mem_of_getElem? hq0)))
                  · injection hEqA with hψ hloc; subst ψ; subst loc'
                    exact inf_mono_tower rules (d1 := 2 * rk0 + 1) (by omega)
                      (tautology rules (RankLe_mono hrk_A (RankLe_evalArithNNF A _ env1_Y)) (by omega)
                        List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self))
                  · injection hEqB with hψ hloc; subst ψ; subst loc'
                    exact inf_mono_tower rules (d1 := 2 * rk0 + 1) (by omega)
                      (tautology rules (RankLe_mono hrk_B (RankLe_evalArithNNF B _ env1_Y)) (by omega)
                        List.mem_cons_self
                        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
                | and A B =>
                  let st0 : TreeState := { st with queue := rest ++ [(A, loc)] }
                  let st1 : TreeState := { st with queue := rest ++ [(B, loc)] }
                  have hStep0 : stepTreeState YVar baseEnv0 path.length st 0 = some st0 := by
                    simp [stepTreeState, hd4_0, hd4_2, hq_st, st0]
                  have hStep1 : stepTreeState YVar baseEnv0 path.length st 1 = some st1 := by
                    simp [stepTreeState, hd4_0, hd4_2, hq_st, st1]
                  have hU_eq : U_neg =
                      .or (nodeInvForm Y_c baseEnv0 env1_Y st0).neg
                          (nodeInvForm Y_c baseEnv0 env1_Y st1).neg := by
                    have hu : unfoldSetCode S_tree (.node m path) =
                        .and (.atomP true S_tree (.node m (path ++ [0])))
                             (.atomP true S_tree (.node m (path ++ [1]))) := by
                      simp [S_tree, unfoldSetCode, unfoldTreeNode, baseEnv0, φ0, hst, hd4_0, hd4_2, hq_st]
                    simp only [U_neg, hu, substPosP, ↓reduceIte, InfForm.neg, hChildG 0 hStep0, hChildG 1 hStep1]
                  rw [hU_eq] at hU_mem
                  have hrk_A : nnfRank A ≤ rk0 := by
                    change max (nnfRank A) (nnfRank B) + 1 ≤ rk0 at h_head_rk; omega
                  have hrk_B : nnfRank B ≤ rk0 := by
                    change max (nnfRank A) (nnfRank B) + 1 ≤ rk0 at h_head_rk; omega
                  refine inf_or_tower rules (by omega) hU_mem ?_
                  refine inf_mono_tower rules (d1 := (d0 + 3) + 2) (by omega) ?_
                  refine inf_ex0_tower rules (d := (d0 + 3) + 1) 0 (by omega)
                    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hQ_mem)) ?_
                  simp only [h_head_get, evalArithNNF]
                  refine inf_and_tower rules (d := d0 + 3) (by omega) (by omega) List.mem_cons_self ?_ ?_
                  · -- Left branch (`E_A` in context): prove `(nodeInv st0).neg`!
                    refine prove_nodeInv_neg rules (d0 := d0) (by omega) (by omega)
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
                      (pass_bits rules (by omega) (by omega)
                        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hB_mem)))))
                      (fun idx ψ loc' hq => ?_)
                      (fun k1 z C loc' hex =>
                        pass_exPool_at rules (by omega) (by omega)
                          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hE_mem))))
                          hex (hInv.exPool_rank (z, C, loc') (List.mem_of_getElem? hex)))
                    rcases getElem?_snoc_cases rest (A, loc) idx hq with ⟨_, hq0⟩ | ⟨_, hEqA⟩
                    · exact pass_queue_at rules (by omega) (by omega)
                        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hQ_mem))))
                        (h_rest_get idx ψ loc' hq0)
                        (hInv.queue_rank (ψ, loc') (hq_st ▸ List.mem_cons_of_mem _ (List.mem_of_getElem? hq0)))
                    · injection hEqA with hψ hloc; subst ψ; subst loc'
                      exact inf_mono_tower rules (d1 := 2 * rk0 + 1) (by omega)
                        (tautology rules (RankLe_mono hrk_A (RankLe_evalArithNNF A _ env1_Y)) (by omega)
                          List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self))
                  · -- Right branch (`E_B` in context): prove `(nodeInv st1).neg`!
                    refine prove_nodeInv_neg rules (d0 := d0) (by omega) (by omega)
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                        (List.mem_cons_of_mem _ List.mem_cons_self)))
                      (pass_bits rules (by omega) (by omega)
                        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hB_mem)))))
                      (fun idx ψ loc' hq => ?_)
                      (fun k1 z C loc' hex =>
                        pass_exPool_at rules (by omega) (by omega)
                          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hE_mem))))
                          hex (hInv.exPool_rank (z, C, loc') (List.mem_of_getElem? hex)))
                    rcases getElem?_snoc_cases rest (B, loc) idx hq with ⟨_, hq0⟩ | ⟨_, hEqB⟩
                    · exact pass_queue_at rules (by omega) (by omega)
                        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hQ_mem))))
                        (h_rest_get idx ψ loc' hq0)
                        (hInv.queue_rank (ψ, loc') (hq_st ▸ List.mem_cons_of_mem _ (List.mem_of_getElem? hq0)))
                    · injection hEqB with hψ hloc; subst ψ; subst loc'
                      exact inf_mono_tower rules (d1 := 2 * rk0 + 1) (by omega)
                        (tautology rules (RankLe_mono hrk_B (RankLe_evalArithNNF B _ env1_Y)) (by omega)
                          List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self))
                | ex0 z A =>
                  let st' : TreeState := { st with queue := rest, exPool := st.exPool ++ [(z, A, loc)] }
                  have hStep0 : stepTreeState YVar baseEnv0 path.length st 0 = some st' := by
                    simp [stepTreeState, hd4_0, hd4_2, hq_st, st']
                  have hU_eq : U_neg = (nodeInvForm Y_c baseEnv0 env1_Y st').neg := by
                    have hu : unfoldSetCode S_tree (.node m path) =
                        .atomP true S_tree (.node m (path ++ [0])) := by
                      simp [S_tree, unfoldSetCode, unfoldTreeNode, baseEnv0, φ0, hst, hd4_0, hd4_2, hq_st]
                    simp only [U_neg, hu, substPosP, ↓reduceIte, hChildG 0 hStep0]
                  rw [hU_eq] at hU_mem
                  refine inf_mono_tower rules (d1 := d0 + 3) (by omega) ?_
                  refine prove_nodeInv_neg rules (d0 := d0) (by omega) (by omega) hU_mem
                    (pass_bits rules (by omega) (by omega) hB_mem)
                    (fun idx ψ loc' hq =>
                      pass_queue_at rules (by omega) (by omega) hQ_mem
                        (h_rest_get idx ψ loc' hq)
                        (hInv.queue_rank (ψ, loc') (hq_st ▸ List.mem_cons_of_mem _ (List.mem_of_getElem? hq))))
                    (fun k1 z' A' loc' hex => ?_)
                  rcases getElem?_snoc_cases st.exPool (z, A, loc) k1 hex with
                    ⟨_, hex0⟩ | ⟨_, hEq_tr⟩
                  · exact pass_exPool_at rules (by omega) (by omega) hE_mem hex0
                      (hInv.exPool_rank (z', A', loc') (List.mem_of_getElem? hex0))
                  · injection hEq_tr with hz hEq_pair
                    injection hEq_pair with hA hloc
                    subst z'; subst A'; subst loc'
                    exact pass_queue_at rules (rk := rk0) (by omega) (by omega) hQ_mem h_head_get h_head_rk
                | all0 z A =>
                  let st_c (c : Nat) : TreeState := { st with queue := rest ++ [(A, (z, c) :: loc)] }
                  have hStep_c : ∀ c, stepTreeState YVar baseEnv0 path.length st c = some (st_c c) := by
                    intro c; simp [stepTreeState, hd4_0, hd4_2, hq_st, st_c]
                  have hU_eq : U_neg =
                      .ex0 (fun c => .and (.guardN true c)
                        (nodeInvForm Y_c baseEnv0 env1_Y (st_c c)).neg) := by
                    have hu : unfoldSetCode S_tree (.node m path) =
                        .all0 (fun c => .or (.guardN false c) (.atomP true S_tree (.node m (path ++ [c])))) := by
                      simp [S_tree, unfoldSetCode, unfoldTreeNode, baseEnv0, φ0, hst, hd4_0, hd4_2, hq_st]
                    simp only [U_neg, hu, substPosP, ↓reduceIte, InfForm.neg, Bool.not_false]
                    congr 1; funext c; congr 1
                    exact congrArg InfForm.neg (hChildG c (hStep_c c))
                  rw [hU_eq] at hU_mem
                  have hrk_A : nnfRank A ≤ rk0 := by
                    change nnfRank A + 2 ≤ rk0 at h_head_rk; omega
                  -- Instantiate `queueDisj` at `0` and unpack `.all0` + `.or`!
                  refine inf_mono_tower rules (d1 := (d0 + 3) + 5) (by omega) ?_
                  refine inf_ex0_tower rules (d := (d0 + 3) + 4) 0 (by omega) hQ_mem ?_
                  simp only [h_head_get, evalArithNNF]
                  refine inf_all0_tower rules (d := (d0 + 3) + 3) (by omega) List.mem_cons_self (fun c => ?_)
                  refine inf_or_tower rules (d := (d0 + 3) + 2) (by omega) List.mem_cons_self ?_
                  refine inf_ex0_tower rules (d := (d0 + 3) + 1) c (by omega)
                    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hU_mem)))) ?_
                  refine inf_and_tower rules (d := d0 + 3) (by omega) (by omega) List.mem_cons_self ?_ ?_
                  · exact .axN (hasOmega_towerOmega (by omega)) List.mem_cons_self
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
                  · refine prove_nodeInv_neg rules (d0 := d0) (by omega) (by omega) List.mem_cons_self
                      (pass_bits rules (by omega) (by omega)
                        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hB_mem)))))))
                      (fun idx ψ loc' hq => ?_)
                      (fun k1 z' C loc' hex =>
                        pass_exPool_at rules (by omega) (by omega)
                          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hE_mem))))))
                          hex (hInv.exPool_rank (z', C, loc') (List.mem_of_getElem? hex)))
                    rcases getElem?_snoc_cases rest (A, (z, c) :: loc) idx hq with
                      ⟨_, hq0⟩ | ⟨_, hEqA⟩
                    · exact pass_queue_at rules (by omega) (by omega)
                        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hQ_mem))))))
                        (h_rest_get idx ψ loc' hq0)
                        (hInv.queue_rank (ψ, loc') (hq_st ▸ List.mem_cons_of_mem _ (List.mem_of_getElem? hq0)))
                    · injection hEqA with hψ hloc; subst ψ; subst loc'
                      exact inf_mono_tower rules (d1 := 2 * rk0 + 1) (by omega)
                        (tautology rules (RankLe_mono hrk_A (RankLe_evalArithNNF A _ env1_Y)) (by omega)
                          List.mem_cons_self
                          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
      · have hGm : G (.node m path) = .lit true := by simp [G, hmn]
        rw [hGm]
        exact .axLit (hasOmega_towerOmega (by omega)) (List.mem_cons_of_mem _ List.mem_cons_self)

end BuchholzOrdinals.ProofTheory

