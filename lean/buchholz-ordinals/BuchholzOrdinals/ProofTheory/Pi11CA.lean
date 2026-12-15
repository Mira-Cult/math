import BuchholzOrdinals.ProofTheory.FailBranch
import BuchholzOrdinals.ProofTheory.HilbertAxioms

/-!
# Full `Π¹₁` Comprehension Embedding (`§4.13b` Part 2b: `failBranch_refutes` & `embed_pi11_ca`)

Completes Direction 2 (`¬W_Φ([]) → ¬Φ(S_fb)`) of Buchholz's `Π¹₁` comprehension analysis by
structural recursion over `ArithNNF` along the canonical leftmost failing branch (`SetCode.failBranch`),
and combines it with `pi11_soundness` (`SearchTreeSound.lean`) to prove `embed_pi11_ca`.
-/
set_option autoImplicit false

namespace BuchholzOrdinals.ProofTheory

open PALogic.Spec
open L2Logic
open BuchholzOrdinals
open BuchholzOrdinals.Ordinal

/-! ## 1. Queue Membership & Failing-Branch Extension Combinators -/

private theorem exists_getElem?_of_mem {α : Type} {x : α} :
    {xs : List α} → x ∈ xs → ∃ idx : Nat, idx < xs.length ∧ xs[idx]? = some x
  | [], h => nomatch h
  | y :: ys, h => by
    rcases List.mem_cons.mp h with rfl | htl
    · exact ⟨0, by simp, rfl⟩
    · obtain ⟨idx, hlt, hget⟩ := exists_getElem?_of_mem htl
      exact ⟨idx + 1, by simp; omega, hget⟩

private theorem getD_take_of_lt : (xs : List Nat) → {k idx : Nat} → idx < k →
    (xs.take k).getD idx 0 = xs.getD idx 0
  | [], _, _, _ => by simp [List.getD]
  | _, 0, _, h => nomatch h
  | x :: _, _ + 1, 0, _ => by simp [List.take, List.getD]
  | _ :: xs, k + 1, idx + 1, h => by
    simpa [List.take, List.getD] using getD_take_of_lt xs (k := k) (idx := idx) (by omega)

/-- Extend any failing-branch prefix `p0` (`p0.length ≤ d_len`) to a reachable failing-branch path
    `p_ext` of exact length `d_len` whenever `.guardN false d_len ∈ Δ`! -/
theorem fb_extend_to_len [HydraRule] (rules : OrdRules) {r d_cont K : Nat}
    {α : L2.Form} {xVar YVar : Nat} {ρ : List (Nat × Nat)} {σ : List (Nat × SetCode)}
    {n d_len : Nat} {p0 : List Nat} {Δ : List InfForm}
    (hr : 8 ≤ r) (hK : 4 ≤ K) (hd_cont : 1 ≤ d_cont)
    (hle : p0.length ≤ d_len)
    (hFB0 : (onFailBranchForm (.pi11 α xVar YVar ρ σ) n p0).neg ∈ Δ)
    (hGd_len : InfForm.guardN false d_len ∈ Δ)
    (hCont : ∀ (p_ext : List Nat) (st_ext : TreeState),
      p_ext.length = d_len →
      p_ext.take p0.length = p0 →
      stateAt (toArithNNF true α) YVar ((lookupNum ρ).update xVar n) p_ext = some st_ext →
      InfProof r (towerOmega d_cont) K
        ((onFailBranchForm (.pi11 α xVar YVar ρ σ) n p_ext).neg ::
         InfForm.guardN false p_ext.length :: Δ)) :
    InfProof r (towerOmega (d_cont + 55)) K Δ := by
  let S_tree := SetCode.pi11 α xVar YVar ρ σ
  have hEx_rk : RankLe 7 (exFailBranchAt S_tree n d_len) :=
    RankLe_exFailBranchAt S_tree n d_len
  -- Left cut premise: derive `exFailBranchAt S_tree n d_len :: Δ` via `fb_put_W (m := 0)` + `onFailBranch_exists`!
  have hd_ex : InfProof r (towerOmega (d_cont + 54)) K (exFailBranchAt S_tree n d_len :: Δ) := by
    refine inf_mono_tower rules (d1 := 49) (by omega) ?_
    refine fb_put_W rules (by omega) (d := 46) (by omega) (m := 0) (Nat.zero_le _)
      (List.mem_cons_of_mem _ hFB0) ?_
    simp only [List.take]
    have hex0 := onFailBranch_exists rules (r := r) (K := K) (α := α) (xVar := xVar)
      (YVar := YVar) (ρ := ρ) (σ := σ) (n := n) (d := d_len)
      (Γ := InfForm.atomP true S_tree (.node n []) :: Δ)
      hr hK List.mem_cons_self (List.mem_cons_of_mem _ hGd_len)
    exact weaken_ctx rules hex0 (subCtx_comm_head _ _ _)
  refine inf_cut_tower rules (r' := 7) (d := d_cont + 54) (by omega) (by omega) (by omega)
    hEx_rk hd_ex ?_
  have hNeg_eq : (exFailBranchAt S_tree n d_len).neg =
      .all0 (fun code => .or (.lit (!decide ((decodeList code).length = d_len)))
        (onFailBranchForm S_tree n (decodeList code)).neg) := by
    simp [exFailBranchAt, InfForm.neg]
  have hNeg_mem :
      InfForm.all0 (fun code => .or (.lit (!decide ((decodeList code).length = d_len)))
        (onFailBranchForm S_tree n (decodeList code)).neg) ∈
      (exFailBranchAt S_tree n d_len).neg :: Δ := by
    rw [← hNeg_eq]; exact List.mem_cons_self
  refine inf_all0_tower rules (d := d_cont + 53) (by omega) hNeg_mem (fun code => ?_)
  refine inf_or_tower rules (d := d_cont + 52) (by omega) List.mem_cons_self ?_
  let p_ext := decodeList code
  by_cases hlen : p_ext.length = d_len
  · by_cases hcompat : p0.take (min p0.length p_ext.length) = p_ext.take (min p0.length p_ext.length)
    · have hpfx : p_ext.take p0.length = p0 :=
        eq_take_of_le (by omega) hcompat
      cases hst_ext : stateAt (toArithNNF true α) YVar ((lookupNum ρ).update xVar n) p_ext with
      | none =>
        refine inf_mono_tower rules (d1 := 6) (by omega) ?_
        exact fb_stateAt_none_elim rules (by omega) hst_ext
          (List.mem_cons_of_mem _ List.mem_cons_self)
      | some st_ext =>
        refine inf_mono_tower rules (d1 := d_cont) (by omega) ?_
        have hc := hCont p_ext st_ext hlen hpfx hst_ext
        refine weaken_ctx rules hc (fun X hX => ?_)
        rcases List.mem_cons.mp hX with rfl | hx1
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rcases List.mem_cons.mp hx1 with rfl | hmg
          · rw [hlen]
            exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hGd_len)))
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmg)))
    · refine inf_mono_tower rules (d1 := 10) (by omega) ?_
      exact fb_incompat rules (by omega) hcompat
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hFB0))))
        (List.mem_cons_of_mem _ List.mem_cons_self)
  · have hdec : (!decide (p_ext.length = d_len)) = true := by simp [hlen]
    rw [hdec]; exact .axLit (hasOmega_towerOmega (by omega)) List.mem_cons_self

/-- Drain any queued item `(ψ, loc) ∈ st0.queue` at `p0` up to the head of the queue at an odd-depth
    extension `p1` (`p1.length % 2 = 1`) along with its chosen failing-branch step `p1 ++ [c]`! -/
theorem fb_drain_head [HydraRule] (rules : OrdRules) {r d_body K : Nat}
    {α : L2.Form} {xVar YVar : Nat} {ρ : List (Nat × Nat)} {σ : List (Nat × SetCode)}
    {n : Nat} {ψ : ArithNNF} {loc : List (Nat × Nat)}
    {p0 : List Nat} {st0 : TreeState} {Δ : List InfForm}
    (hr : 8 ≤ r) (hK : 4 ≤ K) (hd_body : 1 ≤ d_body)
    (hst0 : stateAt (toArithNNF true α) YVar ((lookupNum ρ).update xVar n) p0 = some st0)
    (hmem0 : (ψ, loc) ∈ st0.queue)
    (hFB0 : (onFailBranchForm (.pi11 α xVar YVar ρ σ) n p0).neg ∈ Δ)
    (hGd0 : InfForm.guardN false p0.length ∈ Δ)
    (hBody : ∀ (p1 : List Nat) (c : Nat) (st1 st2 : TreeState)
        (rest : List (ArithNNF × List (Nat × Nat))),
      p1.length % 2 = 1 →
      stateAt (toArithNNF true α) YVar ((lookupNum ρ).update xVar n) p1 = some st1 →
      st1.queue = (ψ, loc) :: rest →
      stepTreeState YVar ((lookupNum ρ).update xVar n) p1.length st1 c = some st2 →
      stateAt (toArithNNF true α) YVar ((lookupNum ρ).update xVar n) (p1 ++ [c]) = some st2 →
      InfProof r (towerOmega d_body) K
        ((onFailBranchForm (.pi11 α xVar YVar ρ σ) n p1).neg ::
         (onFailBranchForm (.pi11 α xVar YVar ρ σ) n (p1 ++ [c])).neg ::
         InfForm.guardN false p1.length ::
         InfForm.guardN false (p1 ++ [c]).length :: Δ)) :
    InfProof r (towerOmega (d_body + 75)) K Δ := by
  let S_tree := SetCode.pi11 α xVar YVar ρ σ
  let baseEnv0 := (lookupNum ρ).update xVar n
  let φ0 := toArithNNF true α
  obtain ⟨idx, hidx_lt, hq0⟩ := exists_getElem?_of_mem hmem0
  have hInv0 := stateAt_inv hst0
  have hidx_le : idx ≤ p0.length := by have := hInv0.queue_len; omega
  let d1 := popDepth p0.length idx
  have hd1_odd : d1 % 2 = 1 := popDepth_odd p0.length idx
  have hd1_ge : p0.length ≤ d1 := popDepth_ge p0.length idx
  have hd1_bnd : d1 + 1 ≤ 3 * p0.length + 2 := popDepth_bound hidx_le
  -- Prove `.guardN true (3 * p0.length + 2)` via `prove_N_term`!
  let t3 : PA.Term := .succ (.succ (.mul (.num 3) (.var 0)))
  have ht3_eval : t3.eval (fun _ => p0.length) = 3 * p0.length + 2 := by
    simp [t3, PA.Term.num, PA.Term.eval]
  have ht3_tw : termTower t3 ≤ 10 := by decide
  have hd_bnd : InfProof r (towerOmega 10) K (.guardN true (3 * p0.length + 2) :: Δ) := by
    rw [← ht3_eval]
    refine inf_mono_tower rules ht3_tw ?_
    refine prove_N_term rules (by omega) (fun _ => p0.length) t3 (fun _ _ => ?_)
    exact hGd0
  -- Cut in `.guardN true (3 * p0.length + 2)`, then `.guardN true (d1 + 1)`, then `.guardN true d1`!
  refine inf_cutN_tower rules (by omega) (d := d_body + 74) (by omega)
    (inf_mono_tower rules (d1 := 10) (by omega) hd_bnd) ?_
  have hd_d1p1 : InfProof r (towerOmega 3) K
      (.guardN true (d1 + 1) :: .guardN false (3 * p0.length + 2) :: Δ) :=
    prove_N_le rules (by omega) hd1_bnd List.mem_cons_self
  refine inf_cutN_tower rules (by omega) (d := d_body + 73) (by omega)
    (inf_mono_tower rules (d1 := 3) (by omega) hd_d1p1) ?_
  have hd_d1 : InfProof r (towerOmega 3) K
      (.guardN true d1 :: .guardN false (d1 + 1) :: .guardN false (3 * p0.length + 2) :: Δ) :=
    prove_N_le rules (by omega) (Nat.le_succ d1) List.mem_cons_self
  refine inf_cutN_tower rules (by omega) (d := d_body + 72) (by omega)
    (inf_mono_tower rules (d1 := 3) (by omega) hd_d1) ?_
  -- Extend `p0` to `p_next` of length `d1 + 1`!
  refine inf_mono_tower rules (d1 := (d_body + 15) + 55) (by omega) ?_
  refine fb_extend_to_len rules hr hK (d_cont := d_body + 15) (by omega)
    (d_len := d1 + 1) (by omega)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hFB0)))
    (List.mem_cons_of_mem _ List.mem_cons_self)
    (fun p_next st2 hlen_next hpfx_next hst2 => ?_)
  let p1 := p_next.take d1
  let c := p_next.getD d1 0
  have hp_snoc : p_next = p1 ++ [c] := by
    have := take_succ_eq_snoc_getD p_next d1 (by omega)
    rwa [← hlen_next, List.take_length] at this
  have hp1_len : p1.length = d1 := List.length_take_of_le (by omega)
  have hp1_pfx : p1.take p0.length = p0 := by
    change (p_next.take d1).take p0.length = p0
    rw [List.take_take, Nat.min_eq_left hd1_ge]
    exact hpfx_next
  have hst2_snoc : stateAt φ0 YVar baseEnv0 (p1 ++ [c]) = some st2 := by
    rwa [← hp_snoc]
  have hst1_ex : ∃ st1, stateAt φ0 YVar baseEnv0 p1 = some st1 ∧
      stepTreeState YVar baseEnv0 p1.length st1 c = some st2 := by
    have hsn := hst2_snoc
    rw [stateAt_snoc] at hsn
    cases h1 : stateAt φ0 YVar baseEnv0 p1 with
    | none => rw [h1] at hsn; nomatch hsn
    | some st1 => rw [h1] at hsn; exact ⟨st1, rfl, hsn⟩
  obtain ⟨st1, hst1, hstep1⟩ := hst1_ex
  obtain ⟨rest, hq1⟩ := stateAt_queue_at_popDepth hst0 hq0 hp1_pfx hp1_len hst1
  -- Cut `onFailBranchForm S_tree n p1` (`RankLe 5 < 8 ≤ r`) via `fb_prefix`!
  have hd_fb_p1 : InfProof r (towerOmega (d_body + 14)) K
      (onFailBranchForm S_tree n p1 ::
       (onFailBranchForm S_tree n p_next).neg ::
       InfForm.guardN false p_next.length ::
       InfForm.guardN false d1 ::
       InfForm.guardN false (d1 + 1) ::
       InfForm.guardN false (3 * p0.length + 2) :: Δ) := by
    refine inf_mono_tower rules (d1 := 11) (by omega) ?_
    exact fb_prefix rules (by omega) (k := d1) (by omega) List.mem_cons_self
  refine inf_cut_tower rules (r' := 5) (d := d_body + 14) (by omega) (by omega) (by omega)
    (RankLe_onFailBranchForm S_tree n p1) hd_fb_p1 ?_
  refine inf_mono_tower rules (d1 := d_body) (by omega) ?_
  have hb := hBody p1 c st1 st2 rest (by rw [hp1_len]; exact hd1_odd) hst1 hq1 hstep1 hst2_snoc
  refine weaken_ctx rules hb (fun X hX => ?_)
  rcases List.mem_cons.mp hX with rfl | hx1
  · exact List.mem_cons_self
  · rcases List.mem_cons.mp hx1 with rfl | hx2
    · rw [← hp_snoc]; exact List.mem_cons_of_mem _ List.mem_cons_self
    · rcases List.mem_cons.mp hx2 with rfl | hx3
      · rw [hp1_len]
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self))
      · rcases List.mem_cons.mp hx3 with rfl | hmg
        · rw [← hp_snoc]
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ hmg)))))

/-! ## 2. Structural Refutation of `ArithNNF` Along `SetCode.failBranch` (`failBranch_refutes_aux`) -/

def fbRefuteTower : ArithNNF → Nat
  | .eq _ _ _  => 100
  | .lt _ _ _  => 100
  | .mem _ t _ => termTower t + 170
  | .and A B   => max (fbRefuteTower A) (fbRefuteTower B) + 100
  | .or  A B   => max (fbRefuteTower A) (fbRefuteTower B) + 100
  | .all0 _ A  => fbRefuteTower A + 100
  | .ex0  _ A  => fbRefuteTower A + 160

theorem fbRefuteTower_ge_100 : (ψ : ArithNNF) → 100 ≤ fbRefuteTower ψ
  | .eq _ _ _  => Nat.le_refl 100
  | .lt _ _ _  => Nat.le_refl 100
  | .mem _ _ _ => by simp [fbRefuteTower]
  | .and _ _   => by simp [fbRefuteTower]
  | .or  _ _   => by simp [fbRefuteTower]
  | .all0 _ _  => by simp [fbRefuteTower]
  | .ex0  _ _  => by simp [fbRefuteTower]

/-- Core completeness induction (`§4.13b`): any queued formula `(ψ, loc) ∈ st0.queue` at a node `p0`
    on the canonical failing branch is refuted under `YVar ↦ SetCode.failBranch α xVar YVar ρ σ n`! -/
theorem failBranch_refutes_aux [HydraRule] (rules : OrdRules)
    (α : L2.Form) (xVar YVar n : Nat)
    (ρ : List (Nat × Nat)) (σ : List (Nat × SetCode))
    (env1 : CodeSetEnv)
    (hSetLookup : ∀ Z ∈ α.freeSetVars, Z ≠ YVar → lookupSetOpt σ Z = some (env1 Z))
    {r K : Nat} (hr : 13 ≤ r) (hK : 4 ≤ K) :
    (ψ : ArithNNF) →
    ∀ (loc : List (Nat × Nat)) (p0 : List Nat) (st0 : TreeState) (Γ : List InfForm),
    stateAt (toArithNNF true α) YVar ((lookupNum ρ).update xVar n) p0 = some st0 →
    (ψ, loc) ∈ st0.queue →
    (onFailBranchForm (.pi11 α xVar YVar ρ σ) n p0).neg ∈ Γ →
    InfForm.guardN false p0.length ∈ Γ →
    InfForm.guardN false (stg (.failBranch α xVar YVar ρ σ n)) ∈ Γ →
    (∀ v ∈ nnfFreeNumVars ψ, InfForm.guardN false (applyLoc ((lookupNum ρ).update xVar n) loc v) ∈ Γ) →
    InfProof r (towerOmega (fbRefuteTower ψ)) K
      ((evalArithNNF (applyLoc ((lookupNum ρ).update xVar n) loc)
        (env1.update YVar (.failBranch α xVar YVar ρ σ n)) ψ).neg :: Γ)
  | .eq pos t u, loc, p0, st0, Γ, hst0, hmem0, hFB0, hGd0, _, _ => by
    let S_tree := SetCode.pi11 α xVar YVar ρ σ
    let baseEnv0 := (lookupNum ρ).update xVar n
    let env_l := applyLoc baseEnv0 loc
    let b := if pos then decide (t.eval env_l = u.eval env_l)
             else !decide (t.eval env_l = u.eval env_l)
    change InfProof r (towerOmega 100) K (.lit (!b) :: Γ)
    by_cases hb : b = true
    · refine inf_mono_tower rules (d1 := 6 + 75) (by omega) ?_
      refine fb_drain_head rules (by omega) hK (d_body := 6) (by omega) hst0 hmem0
        (List.mem_cons_of_mem _ hFB0) (List.mem_cons_of_mem _ hGd0)
        (fun p1 _ st1 _ rest hp1_odd hst1 hq1 _ _ => ?_)
      have hd4_0 : (p1.length % 4 == 0) = false := Bool.eq_false_iff.mpr fun h => by
        have := beq_iff_eq.mp h; omega
      have hd4_2 : (p1.length % 4 == 2) = false := Bool.eq_false_iff.mpr fun h => by
        have := beq_iff_eq.mp h; omega
      refine fb_put_W rules (by omega) (d := 3) (by omega) (m := p1.length) (Nat.le_refl _)
        List.mem_cons_self ?_
      rw [List.take_length]
      refine inf_stepP_tower rules (by omega) (by omega) List.mem_cons_self ?_
      have hu : unfoldSetCode S_tree (.node n p1) =
          .or (.lit b) (.atomP true S_tree (.node n (p1 ++ [0]))) := by
        simp [S_tree, unfoldSetCode, unfoldTreeNode, baseEnv0, hst1, hd4_0, hd4_2, hq1, env_l, b]
      rw [hu, hb]
      refine inf_or_tower rules (d := 1) (by omega) List.mem_cons_self ?_
      exact .axLit (hasOmega_towerOmega (Nat.le_refl 1)) List.mem_cons_self
    · have hnb : (!b) = true := by rw [Bool.eq_false_iff.mpr hb]; rfl
      rw [hnb]
      exact .axLit (hasOmega_towerOmega (by omega)) List.mem_cons_self
  | .lt pos t u, loc, p0, st0, Γ, hst0, hmem0, hFB0, hGd0, _, _ => by
    let S_tree := SetCode.pi11 α xVar YVar ρ σ
    let baseEnv0 := (lookupNum ρ).update xVar n
    let env_l := applyLoc baseEnv0 loc
    let b := if pos then decide (t.eval env_l < u.eval env_l)
             else !decide (t.eval env_l < u.eval env_l)
    change InfProof r (towerOmega 100) K (.lit (!b) :: Γ)
    by_cases hb : b = true
    · refine inf_mono_tower rules (d1 := 6 + 75) (by omega) ?_
      refine fb_drain_head rules (by omega) hK (d_body := 6) (by omega) hst0 hmem0
        (List.mem_cons_of_mem _ hFB0) (List.mem_cons_of_mem _ hGd0)
        (fun p1 _ st1 _ rest hp1_odd hst1 hq1 _ _ => ?_)
      have hd4_0 : (p1.length % 4 == 0) = false := Bool.eq_false_iff.mpr fun h => by
        have := beq_iff_eq.mp h; omega
      have hd4_2 : (p1.length % 4 == 2) = false := Bool.eq_false_iff.mpr fun h => by
        have := beq_iff_eq.mp h; omega
      refine fb_put_W rules (by omega) (d := 3) (by omega) (m := p1.length) (Nat.le_refl _)
        List.mem_cons_self ?_
      rw [List.take_length]
      refine inf_stepP_tower rules (by omega) (by omega) List.mem_cons_self ?_
      have hu : unfoldSetCode S_tree (.node n p1) =
          .or (.lit b) (.atomP true S_tree (.node n (p1 ++ [0]))) := by
        simp [S_tree, unfoldSetCode, unfoldTreeNode, baseEnv0, hst1, hd4_0, hd4_2, hq1, env_l, b]
      rw [hu, hb]
      refine inf_or_tower rules (d := 1) (by omega) List.mem_cons_self ?_
      exact .axLit (hasOmega_towerOmega (Nat.le_refl 1)) List.mem_cons_self
    · have hnb : (!b) = true := by rw [Bool.eq_false_iff.mpr hb]; rfl
      rw [hnb]
      exact .axLit (hasOmega_towerOmega (by omega)) List.mem_cons_self
  | .mem pos t Z, loc, p0, st0, Γ, hst0, hmem0, hFB0, hGd0, hStgFb, hNumG => by
    let S_tree := SetCode.pi11 α xVar YVar ρ σ
    let S_fb := SetCode.failBranch α xVar YVar ρ σ n
    let baseEnv0 := (lookupNum ρ).update xVar n
    let env_l := applyLoc baseEnv0 loc
    let mv := t.eval env_l
    let env1_fb := env1.update YVar S_fb
    let d_b0 := termTower t + 93
    refine inf_mono_tower rules (d1 := (d_b0 + 2) + 75) (by simp [fbRefuteTower, d_b0]) ?_
    refine fb_drain_head rules (by omega) hK (d_body := d_b0 + 2) (by omega) hst0 hmem0
      (List.mem_cons_of_mem _ hFB0) (List.mem_cons_of_mem _ hGd0)
      (fun p1 c st1 _ rest hp1_odd hst1 hq1 _ _ => ?_)
    have hd4_0 : (p1.length % 4 == 0) = false := Bool.eq_false_iff.mpr fun h => by
      have := beq_iff_eq.mp h; omega
    have hd4_2 : (p1.length % 4 == 2) = false := Bool.eq_false_iff.mpr fun h => by
      have := beq_iff_eq.mp h; omega
    by_cases hZY : Z == YVar
    · have hZY_eq : Z = YVar := beq_iff_eq.mp hZY
      have hGoal_eq : (evalArithNNF env_l env1_fb (.mem pos t Z)).neg = .atomP (!pos) S_fb (.num mv) := by
        simp [evalArithNNF, hZY_eq, env1_fb, CodeSetEnv.update, InfForm.neg, mv]
      -- First prove `.guardN true mv` via `prove_N_term`, then `.guardN true (p1.length + 12 * mv + 6)`!
      let Δ1 := (onFailBranchForm S_tree n p1).neg ::
        (onFailBranchForm S_tree n (p1 ++ [c])).neg ::
        InfForm.guardN false p1.length ::
        InfForm.guardN false (p1 ++ [c]).length ::
        (evalArithNNF env_l env1_fb (.mem pos t Z)).neg :: Γ
      have hd_mv : InfProof r (towerOmega (termTower t)) K (.guardN true mv :: Δ1) := by
        refine prove_N_term rules (by omega) env_l t (fun v hv => ?_)
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hNumG v hv)))))
      refine inf_cutN_tower rules (j := mv) (by omega) (d := d_b0 + 1) (by omega)
        (inf_mono_tower rules (d1 := termTower t) (by omega) hd_mv) ?_
      let d_long := p1.length + (12 * mv + 6)
      let t_long : PA.Term := .add (.var 0) (.add (.mul (.num 12) (.var 1)) (.num 6))
      let env_long : PA.Env := fun i => if i = 0 then p1.length else mv
      have ht_long_eval : t_long.eval env_long = d_long := by
        simp [t_long, env_long, PA.Term.num, PA.Term.eval, d_long]
      have ht_long_tw : termTower t_long ≤ 25 := by decide
      have hd_dlong : InfProof r (towerOmega 25) K
          (.guardN true d_long :: .guardN false mv :: Δ1) := by
        rw [← ht_long_eval]
        refine inf_mono_tower rules ht_long_tw ?_
        refine prove_N_term rules (by omega) env_long t_long (fun v hv => ?_)
        have hv01 : v = 0 ∨ v = 1 := by
          simp [t_long, PA.Term.num, PA.Term.vars] at hv; omega
        rcases hv01 with rfl | rfl
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ List.mem_cons_self))
        · exact List.mem_cons_self
      refine inf_cutN_tower rules (j := d_long) (by omega) (d := d_b0) (by omega)
        (inf_mono_tower rules (d1 := 25) (by omega) hd_dlong) ?_
      -- Extend `p1` to `p_long` of length `d_long = p1.length + 12 * mv + 6`!
      refine inf_mono_tower rules (d1 := 25 + 55) (by omega) ?_
      refine fb_extend_to_len rules (by omega) hK (d_cont := 25) (by omega)
        (d_len := d_long) (by omega)
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        List.mem_cons_self
        (fun p_long st_long hlen_long hpfx_long hst_long => ?_)
      have h4mv_le : 4 * mv + 1 ≤ p_long.length := by omega
      have hGoal_mem : .atomP (!pos) S_fb (.num mv) ∈
          (onFailBranchForm S_tree n p_long).neg ::
          InfForm.guardN false p_long.length ::
          InfForm.guardN false d_long ::
          InfForm.guardN false mv :: Δ1 := by
        rw [← hGoal_eq]
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
      -- Helper for closing when `bit = pos` (contradicting `onFailBranchForm` on `p_long`)!
      have hClose_pos_match : ∀ (bit : Bool),
          (if pos then bit else !bit) = true →
          p_long.getD (4 * mv) 0 = (if bit then 1 else 0) →
          InfProof r (towerOmega 25) K
            ((onFailBranchForm S_tree n p_long).neg ::
             InfForm.guardN false p_long.length ::
             InfForm.guardN false d_long ::
             InfForm.guardN false mv :: Δ1) := fun bit hb_true hc_gd => by
        by_cases hd1_ge_4mv : 4 * mv + 1 ≤ p1.length
        · -- `p1` already determined `bits[mv]? = some bit`!
          have hp1_gd : p1.getD (4 * mv) 0 = p_long.getD (4 * mv) 0 := by
            rw [← hpfx_long]
            exact getD_take_of_lt p_long (by omega)
          have hbit_p1 : st1.bits[mv]? = some bit := by
            rcases stateAt_bit_at_4k hst1 hd1_ge_4mv with ⟨h0, hb0⟩ | ⟨h1, hb1⟩
            · rw [hp1_gd, hc_gd] at h0
              cases bit <;> simp at h0; exact hb0
            · rw [hp1_gd, hc_gd] at h1
              cases bit <;> simp at h1; exact hb1
          refine inf_mono_tower rules (d1 := 6) (by omega) ?_
          refine fb_put_W rules (by omega) (d := 3) (by omega) (m := p1.length) (Nat.le_refl _)
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))) ?_
          rw [List.take_length]
          refine inf_stepP_tower rules (by omega) (by omega) List.mem_cons_self ?_
          have hu : unfoldSetCode S_tree (.node n p1) =
              .or (.lit true) (.atomP true S_tree (.node n (p1 ++ [0]))) := by
            simp [S_tree, unfoldSetCode, unfoldTreeNode, baseEnv0, hst1, hd4_0, hd4_2,
              hq1, hZY, env_l, mv, hbit_p1, hb_true]
          rw [hu]
          refine inf_or_tower rules (d := 1) (by omega) List.mem_cons_self ?_
          exact .axLit (hasOmega_towerOmega (Nat.le_refl 1)) List.mem_cons_self
        · -- `p1.length < 4 * mv + 1`: persist `(.mem pos t Z, loc)` to `p_mid := p_long.take (4 * mv + 1)`, then drain to `p2`!
          let p_mid := p_long.take (4 * mv + 1)
          have hp_mid_len : p_mid.length = 4 * mv + 1 := List.length_take_of_le h4mv_le
          have hp_mid_pfx1 : p_mid.take p1.length = p1 := by
            change (p_long.take (4 * mv + 1)).take p1.length = p1
            rw [List.take_take, Nat.min_eq_left (by omega)]
            exact hpfx_long
          have hst_mid_ex : ∃ st_mid, stateAt (toArithNNF true α) YVar baseEnv0 p_mid = some st_mid := by
            have hsp : p_long = p_mid ++ p_long.drop (4 * mv + 1) :=
              (List.take_append_drop (4 * mv + 1) p_long).symm
            have hl := hst_long; rw [hsp] at hl
            obtain ⟨st_mid, hm, _, _⟩ := stateAt_append_monotone hl
            exact ⟨st_mid, hm⟩
          obtain ⟨st_mid, hst_mid⟩ := hst_mid_ex
          have hmem_mid : (.mem pos t YVar, loc) ∈ st_mid.queue :=
            stateAt_memY_persists hst1 (by rw [hq1, hZY_eq]; exact List.mem_cons_self)
              hp_mid_pfx1 (by rw [hp_mid_len]; exact Nat.le_refl _) hst_mid
          obtain ⟨idx_mid, hidx_mid_lt, hq_mid⟩ := exists_getElem?_of_mem hmem_mid
          have hidx_mid_le : idx_mid ≤ 4 * mv + 1 := by
            have := (stateAt_inv hst_mid).queue_len; omega
          let d2 := popDepth p_mid.length idx_mid
          have hd2_ge : 4 * mv + 1 ≤ d2 := by
            have := popDepth_ge p_mid.length idx_mid; omega
          have hd2_le_long : d2 ≤ p_long.length := by
            have hbnd := popDepth_bound (d0 := p_mid.length) (idx := idx_mid) (by omega)
            omega
          let p2 := p_long.take d2
          have hp2_len : p2.length = d2 := List.length_take_of_le hd2_le_long
          have hp2_odd : p2.length % 2 = 1 := by
            rw [hp2_len]; exact popDepth_odd p_mid.length idx_mid
          have hp2_d4_0 : (p2.length % 4 == 0) = false := Bool.eq_false_iff.mpr fun h => by
            have := beq_iff_eq.mp h; omega
          have hp2_d4_2 : (p2.length % 4 == 2) = false := Bool.eq_false_iff.mpr fun h => by
            have := beq_iff_eq.mp h; omega
          have hp2_pfx_mid : p2.take p_mid.length = p_mid := by
            change (p_long.take d2).take p_mid.length = p_mid
            rw [List.take_take, Nat.min_eq_left (by omega), hp_mid_len]
          have hst_p2_ex : ∃ st2_pop, stateAt (toArithNNF true α) YVar baseEnv0 p2 = some st2_pop := by
            have hsp : p_long = p2 ++ p_long.drop d2 := (List.take_append_drop d2 p_long).symm
            have hl := hst_long; rw [hsp] at hl
            obtain ⟨st2_pop, hm, _, _⟩ := stateAt_append_monotone hl
            exact ⟨st2_pop, hm⟩
          obtain ⟨st2_pop, hst_p2⟩ := hst_p2_ex
          obtain ⟨rest2, hq_p2⟩ :=
            stateAt_queue_at_popDepth hst_mid hq_mid hp2_pfx_mid hp2_len hst_p2
          have hp2_gd : p2.getD (4 * mv) 0 = p_long.getD (4 * mv) 0 :=
            getD_take_of_lt p_long (k := d2) (by omega)
          have hbit_p2 : st2_pop.bits[mv]? = some bit := by
            rcases stateAt_bit_at_4k (k := mv) hst_p2 (by omega) with ⟨h0, hb0⟩ | ⟨h1, hb1⟩
            · rw [hp2_gd, hc_gd] at h0
              cases bit <;> simp at h0; exact hb0
            · rw [hp2_gd, hc_gd] at h1
              cases bit <;> simp at h1; exact hb1
          refine inf_mono_tower rules (d1 := 6) (by omega) ?_
          refine fb_put_W rules (by omega) (d := 3) (by omega) (m := d2) hd2_le_long
            List.mem_cons_self ?_
          change InfProof r (towerOmega 3) K (.atomP true S_tree (.node n p2) :: _)
          refine inf_stepP_tower rules (by omega) (by omega) List.mem_cons_self ?_
          have hu : unfoldSetCode S_tree (.node n p2) =
              .or (.lit true) (.atomP true S_tree (.node n (p2 ++ [0]))) := by
            simp [S_tree, unfoldSetCode, unfoldTreeNode, baseEnv0, hst_p2, hp2_d4_0, hp2_d4_2,
              hq_p2, env_l, mv, hbit_p2, hb_true]
          rw [hu]
          refine inf_or_tower rules (d := 1) (by omega) List.mem_cons_self ?_
          exact .axLit (hasOmega_towerOmega (Nat.le_refl 1)) List.mem_cons_self
      -- Split on `stateAt_bit_at_4k hst_long h4mv_le` and `pos`!
      rcases stateAt_bit_at_4k hst_long h4mv_le with ⟨hc0, _⟩ | ⟨hc1, _⟩
      · cases pos with
        | true =>
          -- `pos = true`, `c = 0`: prove `.atomP false S_fb (.num mv)` via `failBranch_mem_neg`!
          refine inf_mono_tower rules (d1 := 20) (by omega) ?_
          have hneg := failBranch_mem_neg rules hr hK h4mv_le hc0
            (Γ := (onFailBranchForm S_tree n p_long).neg ::
              InfForm.guardN false p_long.length ::
              InfForm.guardN false d_long ::
              InfForm.guardN false mv :: Δ1)
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  (List.mem_cons_of_mem _ hStgFb)))))))))
            List.mem_cons_self
          exact weaken_ctx rules hneg (fun X hX => by
            rcases List.mem_cons.mp hX with rfl | hmg
            · exact hGoal_mem
            · exact hmg)
        | false =>
          exact hClose_pos_match false rfl hc0
      · cases pos with
        | true =>
          exact hClose_pos_match true rfl hc1
        | false =>
          -- `pos = false`, `c = 1`: prove `.atomP true S_fb (.num mv)` via `failBranch_mem_pos`!
          refine inf_mono_tower rules (d1 := 15) (by omega) ?_
          have hpos := failBranch_mem_pos rules (r := r) (K := K) (by omega) h4mv_le hc1
            (Γ := (onFailBranchForm S_tree n p_long).neg ::
              InfForm.guardN false p_long.length ::
              InfForm.guardN false d_long ::
              InfForm.guardN false mv :: Δ1)
            List.mem_cons_self
          exact weaken_ctx rules hpos (fun X hX => by
            rcases List.mem_cons.mp hX with rfl | hmg
            · exact hGoal_mem
            · exact hmg)
    · -- `Z ≠ YVar`: `evalSetAtom σ pos Z mv = .atomP pos (env1 Z) (.num mv)`!
      have hZY_ne : Z ≠ YVar := fun h => hZY (beq_iff_eq.mpr h)
      have hZ_φ0 : Z ∈ nnfFreeSetVars (toArithNNF true α) :=
        (stateAt_inv hst0).queue_setV (.mem pos t Z, loc) hmem0 Z (by simp [nnfFreeSetVars])
      have hZ_α : Z ∈ α.freeSetVars := nnfFreeSetVars_toArithNNF α true Z hZ_φ0
      have hσ_Z : lookupSetOpt σ Z = some (env1 Z) := hSetLookup Z hZ_α hZY_ne
      have hGoal_eq : (evalArithNNF env_l env1_fb (.mem pos t Z)).neg =
          .atomP (!pos) (env1 Z) (.num mv) := by
        simp [evalArithNNF, env1_fb, CodeSetEnv.update, hZY_ne, InfForm.neg, mv]
      refine inf_mono_tower rules (d1 := 6) (by omega) ?_
      refine fb_put_W rules (by omega) (d := 3) (by omega) (m := p1.length) (Nat.le_refl _)
        List.mem_cons_self ?_
      rw [List.take_length]
      refine inf_stepP_tower rules (by omega) (by omega) List.mem_cons_self ?_
      have hu : unfoldSetCode S_tree (.node n p1) =
          .or (.atomP pos (env1 Z) (.num mv)) (.atomP true S_tree (.node n (p1 ++ [0]))) := by
        simp [S_tree, unfoldSetCode, unfoldTreeNode, baseEnv0, hst1, hd4_0, hd4_2,
          hq1, hZY, env_l, mv, evalSetAtom, hσ_Z]
      rw [hu]
      refine inf_or_tower rules (d := 1) (by omega) List.mem_cons_self ?_
      have hGoal_mem : .atomP (!pos) (env1 Z) (.num mv) ∈
          InfForm.atomP pos (env1 Z) (.num mv) ::
          InfForm.atomP true S_tree (.node n (p1 ++ [0])) ::
          InfForm.or (.atomP pos (env1 Z) (.num mv)) (.atomP true S_tree (.node n (p1 ++ [0]))) ::
          InfForm.atomP true S_tree (.node n p1) ::
          (onFailBranchForm S_tree n p1).neg ::
          (onFailBranchForm S_tree n (p1 ++ [c])).neg ::
          InfForm.guardN false p1.length ::
          InfForm.guardN false (p1 ++ [c]).length ::
          (evalArithNNF env_l env1_fb (.mem pos t Z)).neg :: Γ := by
        rw [← hGoal_eq]
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
      cases pos with
      | true =>
        exact .axAtom (hasOmega_towerOmega (Nat.le_refl 1)) List.mem_cons_self hGoal_mem
      | false =>
        exact .axAtom (hasOmega_towerOmega (Nat.le_refl 1)) hGoal_mem List.mem_cons_self
  | .or A B, loc, p0, st0, Γ, hst0, hmem0, hFB0, hGd0, hStgFb, hNumG => by
    let d0 := max (fbRefuteTower A) (fbRefuteTower B)
    have hd0_ge : 100 ≤ d0 := Nat.le_trans (fbRefuteTower_ge_100 A) (Nat.le_max_left _ _)
    refine inf_mono_tower rules (d1 := (d0 + 2) + 75) (by simp [fbRefuteTower, d0]) ?_
    refine fb_drain_head rules (by omega) hK (d_body := d0 + 2) (by omega) hst0 hmem0
      (List.mem_cons_of_mem _ hFB0) (List.mem_cons_of_mem _ hGd0)
      (fun p1 c st1 st2 rest hp1_odd hst1 hq1 hstep1 hst2 => ?_)
    have hd4_0 : (p1.length % 4 == 0) = false := Bool.eq_false_iff.mpr fun h => by
      have := beq_iff_eq.mp h; omega
    have hd4_2 : (p1.length % 4 == 2) = false := Bool.eq_false_iff.mpr fun h => by
      have := beq_iff_eq.mp h; omega
    have hst2_q : st2.queue = rest ++ [(A, loc), (B, loc)] := by
      unfold stepTreeState at hstep1
      simp only [hd4_0, hd4_2, Bool.false_eq_true, ↓reduceIte, hq1] at hstep1
      by_cases hc0 : c == 0
      · simp only [hc0, ↓reduceIte, Option.some.injEq] at hstep1; subst hstep1; rfl
      · simp [hc0] at hstep1
    have hmemA : (A, loc) ∈ st2.queue := by
      rw [hst2_q]; exact List.mem_append_right _ List.mem_cons_self
    have hmemB : (B, loc) ∈ st2.queue := by
      rw [hst2_q]; exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
    refine inf_mono_tower rules (d1 := d0 + 1) (by omega) ?_
    refine inf_and_tower rules (d := d0) (by omega) (by omega)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))) ?_ ?_
    · refine inf_mono_tower rules (d1 := fbRefuteTower A) (Nat.le_max_left _ _) ?_
      exact failBranch_refutes_aux rules α xVar YVar n ρ σ env1 hSetLookup hr hK A loc (p1 ++ [c]) st2 _
        hst2 hmemA
        (List.mem_cons_of_mem _ List.mem_cons_self)
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hStgFb)))))
        (fun v hv => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (hNumG v (List.mem_append_left _ hv)))))))
    · refine inf_mono_tower rules (d1 := fbRefuteTower B) (Nat.le_max_right _ _) ?_
      exact failBranch_refutes_aux rules α xVar YVar n ρ σ env1 hSetLookup hr hK B loc (p1 ++ [c]) st2 _
        hst2 hmemB
        (List.mem_cons_of_mem _ List.mem_cons_self)
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hStgFb)))))
        (fun v hv => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (hNumG v (List.mem_append_right _ hv)))))))
  | .and A B, loc, p0, st0, Γ, hst0, hmem0, hFB0, hGd0, hStgFb, hNumG => by
    let d0 := max (fbRefuteTower A) (fbRefuteTower B)
    have hd0_ge : 100 ≤ d0 := Nat.le_trans (fbRefuteTower_ge_100 A) (Nat.le_max_left _ _)
    refine inf_mono_tower rules (d1 := (d0 + 2) + 75) (by simp [fbRefuteTower, d0]) ?_
    refine fb_drain_head rules (by omega) hK (d_body := d0 + 2) (by omega) hst0 hmem0
      (List.mem_cons_of_mem _ hFB0) (List.mem_cons_of_mem _ hGd0)
      (fun p1 c st1 st2 rest hp1_odd hst1 hq1 hstep1 hst2 => ?_)
    have hd4_0 : (p1.length % 4 == 0) = false := Bool.eq_false_iff.mpr fun h => by
      have := beq_iff_eq.mp h; omega
    have hd4_2 : (p1.length % 4 == 2) = false := Bool.eq_false_iff.mpr fun h => by
      have := beq_iff_eq.mp h; omega
    refine inf_mono_tower rules (d1 := d0 + 1) (by omega) ?_
    refine inf_or_tower rules (d := d0) (by omega)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))) ?_
    unfold stepTreeState at hstep1
    simp only [hd4_0, hd4_2, Bool.false_eq_true, ↓reduceIte, hq1] at hstep1
    cases c with
    | zero =>
      injection hstep1 with hEq; subst hEq
      have hmemA : (A, loc) ∈ rest ++ [(A, loc)] := List.mem_append_right _ List.mem_cons_self
      refine inf_mono_tower rules (d1 := fbRefuteTower A) (Nat.le_max_left _ _) ?_
      exact failBranch_refutes_aux rules α xVar YVar n ρ σ env1 hSetLookup hr hK A loc (p1 ++ [0]) _ _
        hst2 hmemA
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self))))
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hStgFb))))))
        (fun v hv => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (hNumG v (List.mem_append_left _ hv))))))))
    | succ c1 =>
      cases c1 with
      | zero =>
        injection hstep1 with hEq; subst hEq
        have hmemB : (B, loc) ∈ rest ++ [(B, loc)] := List.mem_append_right _ List.mem_cons_self
        refine inf_mono_tower rules (d1 := fbRefuteTower B) (Nat.le_max_right _ _) ?_
        let Γ_B : List InfForm :=
          (onFailBranchForm (.pi11 α xVar YVar ρ σ) n (p1 ++ [1])).neg ::
          InfForm.guardN false (p1 ++ [1]).length ::
          Γ
        have ihB := failBranch_refutes_aux rules α xVar YVar n ρ σ env1 hSetLookup hr hK B loc (p1 ++ [1]) _ Γ_B
          hst2 hmemB
          List.mem_cons_self
          (List.mem_cons_of_mem _ List.mem_cons_self)
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hStgFb))
          (fun v hv => List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (hNumG v (List.mem_append_right _ hv))))
        refine weaken_ctx rules ihB (fun X hX => ?_)
        rcases List.mem_cons.mp hX with rfl | hx1
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rcases List.mem_cons.mp hx1 with rfl | hx2
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ List.mem_cons_self))
          · rcases List.mem_cons.mp hx2 with rfl | hx3
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  (List.mem_cons_of_mem _ hx3))))))
      | succ _ => nomatch hstep1
  | .all0 z A, loc, p0, st0, Γ, hst0, hmem0, hFB0, hGd0, hStgFb, hNumG => by
    have hdA_ge : 100 ≤ fbRefuteTower A := fbRefuteTower_ge_100 A
    refine inf_mono_tower rules (d1 := (fbRefuteTower A + 15) + 75)
      (by simp [fbRefuteTower]) ?_
    refine fb_drain_head rules (by omega) hK (d_body := fbRefuteTower A + 15) (by omega)
      hst0 hmem0 (List.mem_cons_of_mem _ hFB0) (List.mem_cons_of_mem _ hGd0)
      (fun p1 c st1 st2 rest hp1_odd hst1 hq1 hstep1 hst2 => ?_)
    have hd4_0 : (p1.length % 4 == 0) = false := Bool.eq_false_iff.mpr fun h => by
      have := beq_iff_eq.mp h; omega
    have hd4_2 : (p1.length % 4 == 2) = false := Bool.eq_false_iff.mpr fun h => by
      have := beq_iff_eq.mp h; omega
    have hst2_q : st2.queue = rest ++ [(A, (z, c) :: loc)] := by
      unfold stepTreeState at hstep1
      simp only [hd4_0, hd4_2, Bool.false_eq_true, ↓reduceIte, hq1, Option.some.injEq] at hstep1
      subst hstep1; rfl
    have hmemA : (A, (z, c) :: loc) ∈ st2.queue := by
      rw [hst2_q]; exact List.mem_append_right _ List.mem_cons_self
    -- Extract `.guardN true c` via `fb_all0_witness_N`!
    refine inf_cutN_tower rules (j := c) (by omega) (d := fbRefuteTower A + 14) (by omega) ?_ ?_
    · refine inf_mono_tower rules (d1 := 14) (by omega) ?_
      exact fb_all0_witness_N rules (by omega) hst1 hp1_odd hq1
        (List.mem_cons_of_mem _ List.mem_cons_self)
    · -- Instantiate `(evalArithNNF ... (.all0 z A)).neg = .ex0 (fun m => .and (.guardN true m) ...)` at `c`!
      have hGoal_eq :
          (evalArithNNF (applyLoc ((lookupNum ρ).update xVar n) loc)
            (env1.update YVar (.failBranch α xVar YVar ρ σ n)) (.all0 z A)).neg =
          .ex0 (fun m => .and (.guardN true m)
            (evalArithNNF (applyLoc ((lookupNum ρ).update xVar n) ((z, m) :: loc))
              (env1.update YVar (.failBranch α xVar YVar ρ σ n)) A).neg) := by
        simp [evalArithNNF, InfForm.neg, applyLoc]
      have hGoal_mem :
          InfForm.ex0 (fun m => .and (.guardN true m)
            (evalArithNNF (applyLoc ((lookupNum ρ).update xVar n) ((z, m) :: loc))
              (env1.update YVar (.failBranch α xVar YVar ρ σ n)) A).neg) ∈
          InfForm.guardN false c ::
          (onFailBranchForm (.pi11 α xVar YVar ρ σ) n p1).neg ::
          (onFailBranchForm (.pi11 α xVar YVar ρ σ) n (p1 ++ [c])).neg ::
          InfForm.guardN false p1.length ::
          InfForm.guardN false (p1 ++ [c]).length ::
          (evalArithNNF (applyLoc ((lookupNum ρ).update xVar n) loc)
            (env1.update YVar (.failBranch α xVar YVar ρ σ n)) (.all0 z A)).neg :: Γ := by
        rw [← hGoal_eq]
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
      refine inf_mono_tower rules (d1 := fbRefuteTower A + 2) (by omega) ?_
      refine inf_ex0_tower rules (d := fbRefuteTower A + 1) c (by omega) hGoal_mem ?_
      refine inf_and_tower rules (d := fbRefuteTower A) (by omega) (by omega) List.mem_cons_self ?_ ?_
      · exact .axN (hasOmega_towerOmega (by omega)) List.mem_cons_self
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      · exact failBranch_refutes_aux rules α xVar YVar n ρ σ env1 hSetLookup hr hK A
          ((z, c) :: loc) (p1 ++ [c]) st2 _ hst2 hmemA
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ List.mem_cons_self)))
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hStgFb)))))))
          (fun v hv => by
            unfold applyLoc PA.Env.update
            by_cases hvz : v = z
            · subst hvz; simp only [↓reduceIte]
              exact List.mem_cons_of_mem _ List.mem_cons_self
            · simp only [hvz, ↓reduceIte]
              have hv_all : v ∈ nnfFreeNumVars (.all0 z A) :=
                List.mem_filter.mpr ⟨hv, bne_iff_ne.mpr hvz⟩
              exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  (List.mem_cons_of_mem _ (hNumG v hv_all))))))))
  | .ex0 z A, loc, p0, st0, Γ, hst0, hmem0, hFB0, hGd0, hStgFb, hNumG => by
    have hdA_ge : 100 ≤ fbRefuteTower A := fbRefuteTower_ge_100 A
    refine inf_mono_tower rules (d1 := (fbRefuteTower A + 70) + 75)
      (by simp [fbRefuteTower]) ?_
    refine fb_drain_head rules (by omega) hK (d_body := fbRefuteTower A + 70) (by omega)
      hst0 hmem0 (List.mem_cons_of_mem _ hFB0) (List.mem_cons_of_mem _ hGd0)
      (fun p1 c st1 st2 rest hp1_odd hst1 hq1 hstep1 hst2 => ?_)
    have hd4_0 : (p1.length % 4 == 0) = false := Bool.eq_false_iff.mpr fun h => by
      have := beq_iff_eq.mp h; omega
    have hd4_2 : (p1.length % 4 == 2) = false := Bool.eq_false_iff.mpr fun h => by
      have := beq_iff_eq.mp h; omega
    have hc_st2 : c = 0 ∧ st2 = { st1 with queue := rest, exPool := st1.exPool ++ [(z, A, loc)] } := by
      unfold stepTreeState at hstep1
      simp only [hd4_0, hd4_2, Bool.false_eq_true, ↓reduceIte, hq1] at hstep1
      by_cases hc0 : c == 0
      · simp only [hc0, ↓reduceIte, Option.some.injEq] at hstep1
        exact ⟨beq_iff_eq.mp hc0, hstep1.symm⟩
      · simp [hc0] at hstep1
    rcases hc_st2 with ⟨rfl, hst2_eq⟩
    let k1 := st1.exPool.length
    have hk1_le : k1 ≤ p1.length := (stateAt_inv hst1).exPool_len
    have hex_k1 : st2.exPool[k1]? = some (z, A, loc) := by
      rw [hst2_eq]; dsimp only
      rw [List.getElem?_append_right (Nat.le_refl k1)]
      simp [k1]
    -- Unpack `(evalArithNNF ... (.ex0 z A)).neg = .all0 (fun w => .or (.guardN false w) ...)`!
    have hGoal_eq :
        (evalArithNNF (applyLoc ((lookupNum ρ).update xVar n) loc)
          (env1.update YVar (.failBranch α xVar YVar ρ σ n)) (.ex0 z A)).neg =
        .all0 (fun w => .or (.guardN false w)
          (evalArithNNF (applyLoc ((lookupNum ρ).update xVar n) ((z, w) :: loc))
            (env1.update YVar (.failBranch α xVar YVar ρ σ n)) A).neg) := by
      simp [evalArithNNF, InfForm.neg, applyLoc]
    have hGoal_mem :
        InfForm.all0 (fun w => .or (.guardN false w)
          (evalArithNNF (applyLoc ((lookupNum ρ).update xVar n) ((z, w) :: loc))
            (env1.update YVar (.failBranch α xVar YVar ρ σ n)) A).neg) ∈
        (onFailBranchForm (.pi11 α xVar YVar ρ σ) n p1).neg ::
        (onFailBranchForm (.pi11 α xVar YVar ρ σ) n (p1 ++ [0])).neg ::
        InfForm.guardN false p1.length ::
        InfForm.guardN false (p1 ++ [0]).length ::
        (evalArithNNF (applyLoc ((lookupNum ρ).update xVar n) loc)
          (env1.update YVar (.failBranch α xVar YVar ρ σ n)) (.ex0 z A)).neg :: Γ := by
      rw [← hGoal_eq]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    refine inf_all0_tower rules (d := fbRefuteTower A + 69) (by omega) hGoal_mem (fun w => ?_)
    refine inf_or_tower rules (d := fbRefuteTower A + 68) (by omega) List.mem_cons_self ?_
    -- Prove `N(k1)`, `N(nPair k1 w)`, `N(p_idx)`, and `N(4 * p_idx + 3)`!
    let kw_code := nPair k1 w
    let p_idx := nPair kw_code p1.length
    let d_ex := 4 * p_idx + 3
    refine inf_cutN_tower rules (j := k1) (by omega) (d := fbRefuteTower A + 67) (by omega) ?_ ?_
    · refine inf_mono_tower rules (d1 := 3) (by omega) ?_
      exact prove_N_le rules (by omega) hk1_le
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
    refine inf_cutN_tower rules (j := kw_code) (by omega) (d := fbRefuteTower A + 66) (by omega) ?_ ?_
    · refine inf_mono_tower rules (d1 := 12) (by omega) ?_
      exact prove_N_nPair rules hK List.mem_cons_self
        (List.mem_cons_of_mem _ List.mem_cons_self)
    refine inf_cutN_tower rules (j := p_idx) (by omega) (d := fbRefuteTower A + 65) (by omega) ?_ ?_
    · refine inf_mono_tower rules (d1 := 12) (by omega) ?_
      exact prove_N_nPair rules hK List.mem_cons_self
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
    let t_ex : PA.Term := .add (.mul (.num 4) (.var 0)) (.num 3)
    have ht_ex_eval : t_ex.eval (fun _ => p_idx) = d_ex := by
      simp [t_ex, PA.Term.num, PA.Term.eval, d_ex]
    have ht_ex_tw : termTower t_ex ≤ 15 := by decide
    refine inf_cutN_tower rules (j := d_ex) (by omega) (d := fbRefuteTower A + 64) (by omega) ?_ ?_
    · refine inf_mono_tower rules (d1 := 15) (by omega) ?_
      rw [← ht_ex_eval]
      refine inf_mono_tower rules ht_ex_tw ?_
      exact prove_N_term rules (by omega) (fun _ => p_idx) t_ex (fun _ _ => List.mem_cons_self)
    -- Extend `p1 ++ [0]` to `p_ex` of length `d_ex = 4 * p_idx + 3`!
    have hp1_le_pidx : p1.length ≤ p_idx := le_nPair_right kw_code p1.length
    have hlen_p10_le : (p1 ++ [0]).length ≤ d_ex := by simp; omega
    refine inf_mono_tower rules (d1 := fbRefuteTower A + 55) (by omega) ?_
    refine fb_extend_to_len rules (by omega) hK (d_cont := fbRefuteTower A) (by omega)
      (d_len := d_ex) hlen_p10_le
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
      List.mem_cons_self
      (fun p_ex st_after hlen_ex hpfx_ex hst_after => ?_)
    -- Decompose `p_ex = p_pre ++ [c_ex]` where `p_pre.length = 4 * p_idx + 2`!
    let p_pre := p_ex.take (4 * p_idx + 2)
    let c_ex := p_ex.getD (4 * p_idx + 2) 0
    have hp_ex_snoc : p_ex = p_pre ++ [c_ex] := by
      have h1 := take_succ_eq_snoc_getD p_ex (4 * p_idx + 2) (by omega)
      have hlen_ex' : p_ex.length = 4 * p_idx + 2 + 1 := hlen_ex
      rwa [← hlen_ex', List.take_length] at h1
    have hp_pre_len : p_pre.length = 4 * p_idx + 2 := List.length_take_of_le (by omega)
    have hp_pre_pfx : p_pre.take (p1 ++ [0]).length = p1 ++ [0] := by
      change (p_ex.take (4 * p_idx + 2)).take (p1 ++ [0]).length = p1 ++ [0]
      rw [List.take_take, Nat.min_eq_left (by simp; omega)]
      exact hpfx_ex
    have hst_pre_ex : ∃ st_pre,
        stateAt (toArithNNF true α) YVar ((lookupNum ρ).update xVar n) p_pre = some st_pre ∧
        stepTreeState YVar ((lookupNum ρ).update xVar n) (4 * p_idx + 2) st_pre c_ex = some st_after ∧
        st_pre.exPool[k1]? = some (z, A, loc) := by
      have hsn := hst_after
      rw [hp_ex_snoc, stateAt_snoc] at hsn
      cases hpre : stateAt (toArithNNF true α) YVar ((lookupNum ρ).update xVar n) p_pre with
      | none => rw [hpre] at hsn; nomatch hsn
      | some st_pre =>
        rw [hpre, hp_pre_len] at hsn
        have hsp : p_pre = (p1 ++ [0]) ++ p_pre.drop (p1 ++ [0]).length := by
          conv => lhs; rw [← List.take_append_drop (p1 ++ [0]).length p_pre, hp_pre_pfx]
        have hpre2 := hpre; rw [hsp] at hpre2
        obtain ⟨st2', hst2', _, hex_mono⟩ := stateAt_append_monotone hpre2
        rw [hst2] at hst2'; injection hst2' with hEq2; subst hEq2
        exact ⟨st_pre, rfl, hsn, hex_mono k1 (z, A, loc) hex_k1⟩
    obtain ⟨st_pre, _, hstep_ex, hex_pre⟩ := hst_pre_ex
    have hmemA_after : (A, (z, w) :: loc) ∈ st_after.queue := by
      unfold stepTreeState at hstep_ex
      have hd0_ex : ((4 * p_idx + 2) % 4 == 0) = false := Bool.eq_false_iff.mpr fun h => by
        have := beq_iff_eq.mp h; omega
      have hd2_ex : ((4 * p_idx + 2) % 4 == 2) = true := beq_iff_eq.mpr (by omega)
      have hdiv4 : (4 * p_idx + 2) / 4 = p_idx := by omega
      have hunp : nUnpair (nUnpair p_idx).1 = (k1, w) := by
        simp [p_idx, kw_code, nUnpair_nPair]
      simp only [hd0_ex, Bool.false_eq_true, hd2_ex, ↓reduceIte] at hstep_ex
      by_cases hc_ex0 : c_ex == 0
      · simp only [hc_ex0, ↓reduceIte, hdiv4, hunp, hex_pre, Option.some.injEq] at hstep_ex
        subst hstep_ex
        exact List.mem_append_right _ List.mem_cons_self
      · simp [hc_ex0] at hstep_ex
    refine weaken_ctx rules
      (failBranch_refutes_aux rules α xVar YVar n ρ σ env1 hSetLookup hr hK A
        ((z, w) :: loc) p_ex st_after _ hst_after hmemA_after
        List.mem_cons_self
        (List.mem_cons_of_mem _ List.mem_cons_self)
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hStgFb))))))))))))))
        (fun v hv => by
          unfold applyLoc PA.Env.update
          by_cases hvz : v = z
          · subst hvz; simp only [↓reduceIte]
            exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ List.mem_cons_self)))))
          · simp only [hvz, ↓reduceIte]
            have hv_ex : v ∈ nnfFreeNumVars (.ex0 z A) :=
              List.mem_filter.mpr ⟨hv, bne_iff_ne.mpr hvz⟩
            exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hNumG v hv_ex))))))))))))))))
      (fun X hX => by
        rcases List.mem_cons.mp hX with rfl | hmg
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ List.mem_cons_self))))))
        · exact hmg)

/-! ## 3. Full `Π¹₁` Comprehension Axiom (`embed_pi11_ca`, `§4.13b`) -/

private theorem freeNumVars_sub_pi11CAAx (xVar XVar YVar : Nat) (α : L2.Form)
    {v : Nat} (hv : v ∈ α.freeNumVars) (hne : v ≠ xVar) :
    v ∈ (L2.pi11CAAx xVar XVar YVar α).freeNumVars := by
  simp only [L2.pi11CAAx, L2.Form.ex1, L2.Form.iff, L2.Form.and, L2.Form.freeNumVars,
    List.mem_filter, List.mem_append, bne_iff_ne]
  exact ⟨.inl (.inr hv), hne⟩

private theorem freeSetVars_sub_pi11CAAx (xVar XVar YVar : Nat) (α : L2.Form)
    (hfresh : XVar ∉ α.freeSetVars) {Z : Nat} (hZ : Z ∈ α.freeSetVars) (hZY : Z ≠ YVar) :
    Z ∈ (L2.pi11CAAx xVar XVar YVar α).freeSetVars := by
  have hZX : Z ≠ XVar := fun heq => hfresh (heq ▸ hZ)
  simp only [L2.pi11CAAx, L2.Form.ex1, L2.Form.iff, L2.Form.and, L2.Form.freeSetVars,
    List.mem_filter, List.mem_append, bne_iff_ne]
  exact ⟨.inl (.inr ⟨hZ, hZY⟩), hZX⟩

/-- Tower depth for `embed_pi11_ca` before the outer 14 bookkeeping steps. -/
def pi11CATower (α : L2.Form) : Nat :=
  max (2 * l2Rank α + 22) (fbRefuteTower (toArithNNF true α))

/-- Embedding of full `Π¹₁` comprehension (`Pi11CABI.pi11_ca`) into `InfProof` (`§4.13b`). -/
theorem embed_pi11_ca [HydraRule] (rules : OrdRules)
    (xVar XVar YVar : Nat) (α : L2.Form)
    (harith : L2.IsArith α) (_hne : XVar ≠ YVar) (hfresh : XVar ∉ α.freeSetVars)
    (env0 : PA.Env) (env1 : CodeSetEnv)
    {r K : Nat} (hr : max (l2Rank α + 7) 13 ≤ r) (hK : 4 ≤ K) :
    InfProof r (towerOmega (pi11CATower α + 14)) K
      (translateL2 env0 env1 (L2.pi11CAAx xVar XVar YVar α) ::
        EnvGuards (L2.pi11CAAx xVar XVar YVar α) env0 env1) := by
  let vs := α.freeNumVars.filter (· != xVar)
  let Vs := α.freeSetVars.filter (· != YVar)
  let ρ := packNumEnv vs env0
  let σ := packSetEnv Vs env1
  let S_tree := SetCode.pi11 α xVar YVar ρ σ
  let D0 := pi11CATower α
  have hD_ge1 : 2 * l2Rank α + 22 ≤ D0 := Nat.le_max_left _ _
  have hD_ge2 : fbRefuteTower (toArithNNF true α) ≤ D0 := Nat.le_max_right _ _
  have hD_ge100 : 100 ≤ D0 := Nat.le_trans (fbRefuteTower_ge_100 (toArithNNF true α)) hD_ge2
  have hSetLookup : ∀ Z ∈ α.freeSetVars, Z ≠ YVar → lookupSetOpt σ Z = some (env1 Z) := by
    intro Z hZ hZY
    exact lookupSetOpt_packSetEnv env1 (List.mem_filter.mpr ⟨hZ, bne_iff_ne.mpr hZY⟩)
  -- Helper connecting `evalArithNNF baseEnv0 (env1.update YVar Y_c) (toArithNNF true α)` to `translateL2`!
  have hα_bridge : ∀ (n : Nat) (Y_c : SetCode),
      translateL2 (env0.update xVar n) ((env1.update XVar S_tree).update YVar Y_c) α =
        evalArithNNF ((lookupNum ρ).update xVar n) (env1.update YVar Y_c) (toArithNNF true α) := by
    intro n Y_c
    have h1 : translateL2 (env0.update xVar n) ((env1.update XVar S_tree).update YVar Y_c) α =
        translateL2 (env0.update xVar n) (env1.update YVar Y_c) α := by
      refine translateL2_congr α (fun _ _ => rfl) (fun Z hZ => ?_)
      unfold CodeSetEnv.update
      by_cases hZY : Z = YVar
      · simp [hZY]
      · have hZX : Z ≠ XVar := fun hh => hfresh (hh ▸ hZ)
        simp [hZY, hZX]
    have h2 : evalArithNNF (env0.update xVar n) (env1.update YVar Y_c) (toArithNNF true α) =
        translateL2 (env0.update xVar n) (env1.update YVar Y_c) α := by
      simpa using evalArithNNF_toArithNNF α harith true (env0.update xVar n) (env1.update YVar Y_c)
    have h3 : evalArithNNF ((lookupNum ρ).update xVar n) (env1.update YVar Y_c) (toArithNNF true α) =
        evalArithNNF (env0.update xVar n) (env1.update YVar Y_c) (toArithNNF true α) := by
      refine evalArithNNF_congr (toArithNNF true α) ?_ (fun _ _ => rfl)
      intro v hv
      have hv_α : v ∈ α.freeNumVars := nnfFreeNumVars_toArithNNF α true v hv
      unfold PA.Env.update
      by_cases hvx : v = xVar
      · simp [hvx]
      · simp only [hvx, ↓reduceIte]
        exact lookupNum_packNumEnv env0 (List.mem_filter.mpr ⟨hv_α, bne_iff_ne.mpr hvx⟩)
    rw [h1, ← h2, h3]
  -- Unpack `.ex1 XVar` at `X_c := S_tree`!
  have hTop_eq : translateL2 env0 env1 (L2.pi11CAAx xVar XVar YVar α) =
      .ex1 (fun X_c => .and (.guardN true (stg X_c))
        (translateL2 env0 (env1.update XVar X_c)
          (.all0 xVar (.iff (.mem (.var xVar) XVar) (.all1 YVar α))))) := by
    simp [L2.pi11CAAx, L2.Form.ex1, translateL2, InfForm.neg, InfForm.neg_neg]
  rw [hTop_eq]
  refine inf_ex1_tower rules (d := D0 + 13) S_tree (by omega) List.mem_cons_self ?_
  refine inf_and_tower rules (d := D0 + 12) (by omega) (by omega) List.mem_cons_self ?_ ?_
  · -- Prove `.guardN true (stg S_tree)` via `prove_N_maxStg_add`!
    have hstg_tree : stg S_tree = maxStg (packSetEnv Vs env1) + 1 := rfl
    rw [hstg_tree]
    refine inf_mono_tower rules (d1 := 3) (by omega) ?_
    refine prove_N_maxStg_add rules (by omega) Vs env1 1 (fun Z hZ => ?_)
    obtain ⟨hZ_α, hZY⟩ := List.mem_filter.mp hZ
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (mem_envGuards_set (freeSetVars_sub_pi11CAAx xVar XVar YVar α hfresh hZ_α (bne_iff_ne.mp hZY))))
  · -- Unpack `.all0 xVar` (`n : Nat`), `.or`, and `.iff` (`.and`)!
    refine inf_all0_tower rules (d := D0 + 11) (by omega) List.mem_cons_self (fun n => ?_)
    refine inf_or_tower rules (d := D0 + 10) (by omega) List.mem_cons_self ?_
    let AllY := translateL2 (env0.update xVar n) (env1.update XVar S_tree) (.all1 YVar α)
    have hIff_eq :
        translateL2 (env0.update xVar n) (env1.update XVar S_tree)
          (.iff (.mem (.var xVar) XVar) (.all1 YVar α)) =
        .and (.or (.atomP false S_tree (.num n)) AllY)
             (.or AllY.neg (.atomP true S_tree (.num n))) := by
      simp [L2.Form.iff, L2.Form.and, translateL2, InfForm.neg, InfForm.neg_neg,
        PA.Term.eval, PA.Env.update, CodeSetEnv.update, AllY]
    refine inf_and_tower rules (d := D0 + 9) (by omega) (by omega)
      (by rw [← hIff_eq]; exact List.mem_cons_of_mem _ List.mem_cons_self) ?_ ?_
    · -- Direction 1 (`pi11_soundness`): `n ∈ S_tree → ∀¹ Y α(n, Y)`!
      refine inf_cutN_tower rules (j := stg S_tree) (by omega) (d := D0 + 8) (by omega) ?_ ?_
      · have hstg_tree : stg S_tree = maxStg (packSetEnv Vs env1) + 1 := rfl
        rw [hstg_tree]
        refine inf_mono_tower rules (d1 := 3) (by omega) ?_
        refine prove_N_maxStg_add rules (by omega) Vs env1 1 (fun Z hZ => ?_)
        obtain ⟨hZ_α, hZY⟩ := List.mem_filter.mp hZ
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _
              (mem_envGuards_set (freeSetVars_sub_pi11CAAx xVar XVar YVar α hfresh hZ_α
                (bne_iff_ne.mp hZY)))))))))
      · refine inf_or_tower rules (d := D0 + 7) (by omega)
          (List.mem_cons_of_mem _ List.mem_cons_self) ?_
        refine inf_all1_tower rules (d := D0 + 6) (by omega)
          (List.mem_cons_of_mem _ List.mem_cons_self) (fun Y_c => ?_)
        refine inf_or_tower rules (d := D0 + 5) (by omega) List.mem_cons_self ?_
        refine inf_mono_tower rules (d1 := 2 * l2Rank α + 22) (by omega) ?_
        have hSound := pi11_soundness rules α xVar YVar n ρ σ env1 Y_c hSetLookup hK (by omega)
          (r := r)
          (Γ := InfForm.guardN false (stg S_tree) :: [])
          List.mem_cons_self
        refine weaken_ctx rules hSound (fun X hX => ?_)
        rcases List.mem_cons.mp hX with rfl | hx1
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ List.mem_cons_self))
        · rcases List.mem_cons.mp hx1 with rfl | hx2
          · rw [← hα_bridge n Y_c]
            exact List.mem_cons_of_mem _ List.mem_cons_self
          · rcases List.mem_cons.mp hx2 with rfl | hx3
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
            · nomatch hx3
    · -- Direction 2 (`failBranch_refutes_aux`): `¬(n ∈ S_tree) → ∃ Y (= S_fb), ¬α(n, Y)`!
      let S_fb := SetCode.failBranch α xVar YVar ρ σ n
      refine inf_cutN_tower rules (j := stg S_fb) (by omega) (d := D0 + 8) (by omega) ?_ ?_
      · have hstg_fb : stg S_fb = maxStg (packSetEnv Vs env1) + 2 := rfl
        rw [hstg_fb]
        refine inf_mono_tower rules (d1 := 4) (by omega) ?_
        refine prove_N_maxStg_add rules (by omega) Vs env1 2 (fun Z hZ => ?_)
        obtain ⟨hZ_α, hZY⟩ := List.mem_filter.mp hZ
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _
              (mem_envGuards_set (freeSetVars_sub_pi11CAAx xVar XVar YVar α hfresh hZ_α
                (bne_iff_ne.mp hZY)))))))))
      · refine inf_or_tower rules (d := D0 + 7) (by omega)
          (List.mem_cons_of_mem _ List.mem_cons_self) ?_
        -- Unfold `.atomP true S_tree (.num n)` to `.atomP true S_tree (.node n [])`!
        refine inf_stepP_tower rules (d := D0 + 6) (by omega) (by omega)
          (List.mem_cons_of_mem _ List.mem_cons_self) ?_
        change InfProof r (towerOmega (D0 + 6)) K (.atomP true S_tree (.node n []) :: AllY.neg :: _)
        -- Instantiate `AllY.neg` at `S_fb`!
        have hAllY_neg : AllY.neg =
            .ex1 (fun Y_c => .and (.guardN true (stg Y_c))
              (translateL2 (env0.update xVar n) ((env1.update XVar S_tree).update YVar Y_c) α).neg) := by
          simp [AllY, translateL2, InfForm.neg]
        refine inf_ex1_tower rules (d := D0 + 5) S_fb (by omega)
          (by rw [← hAllY_neg]; exact List.mem_cons_of_mem _ List.mem_cons_self) ?_
        refine inf_and_tower rules (d := D0 + 4) (by omega) (by omega) List.mem_cons_self ?_ ?_
        · exact .axN (hasOmega_towerOmega (by omega)) List.mem_cons_self
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
        · -- Cut in `.guardN true 0` and `onFailBranchForm S_tree n []`, then apply `failBranch_refutes_aux`!
          refine inf_cutN_tower rules (j := 0) (by omega) (d := D0 + 3) (by omega)
            (inf_mono_tower rules (d1 := 1) (by omega) prove_N_zero) ?_
          refine inf_cut_tower rules (r' := 5) (d := D0 + 2) (by omega) (by omega) (by omega)
            (RankLe_onFailBranchForm S_tree n []) ?_ ?_
          · refine inf_mono_tower rules (d1 := 6) (by omega) ?_
            unfold onFailBranchForm
            refine inf_and_tower rules (d := 5) (by omega) (by omega) List.mem_cons_self ?_ ?_
            · refine inf_all0_tower rules (d := 4) (by omega) List.mem_cons_self (fun m => ?_)
              refine inf_or_tower rules (d := 3) (by omega) List.mem_cons_self ?_
              cases m with
              | zero =>
                simp only [List.take]
                exact .axAtom (hasOmega_towerOmega (by omega))
                  (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
                  (List.mem_cons_of_mem _ List.mem_cons_self)
              | succ m' =>
                have hdec : (!decide (m' + 1 ≤ ([] : List Nat).length)) = true := by simp
                rw [hdec]; exact .axLit (hasOmega_towerOmega (by omega)) List.mem_cons_self
            · refine inf_all0_tower rules (d := 4) (by omega) List.mem_cons_self (fun idx => ?_)
              refine inf_or_tower rules (d := 3) (by omega) List.mem_cons_self ?_
              have hdec : (!decide (idx < ([] : List Nat).length)) = true := by simp
              rw [hdec]; exact .axLit (hasOmega_towerOmega (by omega)) List.mem_cons_self
          · refine inf_mono_tower rules (d1 := fbRefuteTower (toArithNNF true α)) (by omega) ?_
            have hst_nil : stateAt (toArithNNF true α) YVar ((lookupNum ρ).update xVar n) [] =
                some (initTreeState (toArithNNF true α)) := rfl
            have hmem_nil : (toArithNNF true α, []) ∈ (initTreeState (toArithNNF true α)).queue :=
              List.mem_cons_self
            let Γ_min : List InfForm :=
              (onFailBranchForm S_tree n []).neg ::
              InfForm.guardN false 0 ::
              InfForm.guardN false (stg S_fb) ::
              InfForm.guardN false n ::
              EnvGuards (L2.pi11CAAx xVar XVar YVar α) env0 env1
            have hRefute := failBranch_refutes_aux rules α xVar YVar n ρ σ env1 hSetLookup
              (r := r) (K := K) (by omega) hK
              (toArithNNF true α) [] [] (initTreeState (toArithNNF true α)) Γ_min
              hst_nil hmem_nil
              List.mem_cons_self
              (List.mem_cons_of_mem _ List.mem_cons_self)
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
              (fun v hv => by
                have hv_α : v ∈ α.freeNumVars := nnfFreeNumVars_toArithNNF α true v hv
                simp only [applyLoc]
                unfold PA.Env.update
                by_cases hvx : v = xVar
                · subst hvx; simp only [↓reduceIte]
                  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                    (List.mem_cons_of_mem _ List.mem_cons_self))
                · simp only [hvx, ↓reduceIte]
                  have hv_vs : v ∈ vs := List.mem_filter.mpr ⟨hv_α, bne_iff_ne.mpr hvx⟩
                  dsimp only [ρ]
                  rw [lookupNum_packNumEnv env0 hv_vs]
                  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                    (List.mem_cons_of_mem _
                      (mem_envGuards_num (freeNumVars_sub_pi11CAAx xVar XVar YVar α hv_α hvx))))))
            refine weaken_ctx rules hRefute (fun X hX => ?_)
            rcases List.mem_cons.mp hX with rfl | hx1
            · simp only [applyLoc]
              rw [← hα_bridge n S_fb]
              exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
            · rcases List.mem_cons.mp hx1 with rfl | hx2
              · exact List.mem_cons_self
              · rcases List.mem_cons.mp hx2 with rfl | hx3
                · exact List.mem_cons_of_mem _ List.mem_cons_self
                · rcases List.mem_cons.mp hx3 with rfl | hx4
                  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                        (List.mem_cons_of_mem _ List.mem_cons_self))))))
                  · rcases List.mem_cons.mp hx4 with rfl | hx5
                    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                            (List.mem_cons_of_mem _ List.mem_cons_self))))))))
                    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                                (List.mem_cons_of_mem _ hx5))))))))))))))

end BuchholzOrdinals.ProofTheory
