import BuchholzOrdinals.ProofTheory.GuardN

/-!
# Embedding of First-Order and Second-Order Hilbert Axioms & Rules (`Pi11CABI`)

Proves `InfProof` embeddings into `towerOmega` at `K ≥ 4` for all inference rules
(`mp`, `gen0`, `gen1`) and all propositional, quantifier, equality, and `PA` axioms of
`Pi11CABI.Derives`, parameterized by `EnvGuards p env0 env1` (negative `N`-guards on free
number variables `env0 v` and free set-code stages `stg (env1 Z)`).
-/
set_option autoImplicit false

namespace BuchholzOrdinals.ProofTheory

open PALogic.Spec
open L2Logic
open BuchholzOrdinals
open BuchholzOrdinals.Ordinal

/-! ## 1. Free-Variable `N`-Guard Context (`EnvGuards`) -/

/-- Negative `N`-guards for all free number and set variables of an `L2` formula. -/
def EnvGuards (p : L2.Form) (env0 : PA.Env) (env1 : CodeSetEnv) : List InfForm :=
  p.freeNumVars.map (fun v => InfForm.guardN false (env0 v)) ++
  p.freeSetVars.map (fun Z => InfForm.guardN false (stg (env1 Z)))

theorem mem_envGuards_num {p : L2.Form} {env0 : PA.Env} {env1 : CodeSetEnv} {v : Nat}
    (hv : v ∈ p.freeNumVars) : InfForm.guardN false (env0 v) ∈ EnvGuards p env0 env1 :=
  List.mem_append_left _ (List.mem_map.mpr ⟨v, hv, rfl⟩)

theorem mem_envGuards_set {p : L2.Form} {env0 : PA.Env} {env1 : CodeSetEnv} {Z : Nat}
    (hZ : Z ∈ p.freeSetVars) : InfForm.guardN false (stg (env1 Z)) ∈ EnvGuards p env0 env1 :=
  List.mem_append_right _ (List.mem_map.mpr ⟨Z, hZ, rfl⟩)

private theorem taut_l2 [HydraRule] (rules : OrdRules) (p : L2.Form) (env0 : PA.Env) (env1 : CodeSetEnv)
    {r K : Nat} (hK : 1 ≤ K) {Γ : List InfForm}
    (hneg : (translateL2 env0 env1 p).neg ∈ Γ) (hpos : translateL2 env0 env1 p ∈ Γ) :
    InfProof r (towerOmega (2 * l2Rank p + 1)) K Γ :=
  tautology rules (RankLe_translateL2 p env0 env1) hK hneg hpos

/-! ## 2. Inference Rules (`mp`, `gen0`, `gen1`) -/

/-- Modus ponens (`Pi11CABI.mp`), grounding any free variables of `p` absent from `q` at `0` / `.empty`. -/
theorem embed_mp [HydraRule] (rules : OrdRules) {p q : L2.Form} {r1 r2 d1 d2 K : Nat}
    (hK : 4 ≤ K) (_hd1 : 1 ≤ d1) (_hd2 : 1 ≤ d2)
    (hImp : ∀ e0 e1, InfProof r1 (towerOmega d1) K
      (translateL2 e0 e1 (.imp p q) :: EnvGuards (.imp p q) e0 e1))
    (hP : ∀ e0 e1, InfProof r2 (towerOmega d2) K
      (translateL2 e0 e1 p :: EnvGuards p e0 e1))
    (env0 : PA.Env) (env1 : CodeSetEnv) :
    InfProof (max (max r1 r2) (l2Rank p + 1)) (towerOmega (max (max d1 d2) 3 + 3)) K
      (translateL2 env0 env1 q :: EnvGuards q env0 env1) := by
  let r := max (max r1 r2) (l2Rank p + 1)
  let d0 := max (max d1 d2) 3
  let env0' : PA.Env := fun v => if v ∈ q.freeNumVars then env0 v else 0
  let env1' : CodeSetEnv := fun Z => if Z ∈ q.freeSetVars then env1 Z else .empty
  have hq_eq : translateL2 env0' env1' q = translateL2 env0 env1 q :=
    translateL2_congr q
      (fun v hv => by simp [env0', hv])
      (fun Z hZ => by simp [env1', hZ])
  let Γ := translateL2 env0 env1 q :: EnvGuards q env0 env1
  let Γ' := InfForm.guardN false 0 :: InfForm.guardN false 1 :: Γ
  have hguards_sub : ∀ (f : L2.Form), SubCtx (EnvGuards f env0' env1') Γ' := by
    intro f X hX
    rcases List.mem_append.mp hX with hnum | hset
    · rcases List.mem_map.mp hnum with ⟨v, _, rfl⟩
      by_cases hvq : v ∈ q.freeNumVars
      · have heq : env0' v = env0 v := by simp [env0', hvq]
        rw [heq]
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (mem_envGuards_num hvq)))
      · have heq : env0' v = 0 := by simp [env0', hvq]
        rw [heq]
        exact List.mem_cons_self
    · rcases List.mem_map.mp hset with ⟨Z, _, rfl⟩
      by_cases hZq : Z ∈ q.freeSetVars
      · have heq : env1' Z = env1 Z := by simp [env1', hZq]
        rw [heq]
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (mem_envGuards_set hZq)))
      · have heq : env1' Z = .empty := by simp [env1', hZq]
        rw [heq]
        exact List.mem_cons_of_mem _ List.mem_cons_self
  let A := translateL2 env0' env1' p
  have hImp_inv : InfProof r1 (towerOmega d1) K (A.neg :: translateL2 env0' env1' q :: Γ') := by
    refine inv_or rules (hImp env0' env1') ?_
    intro X hX
    rcases List.mem_cons.mp hX with rfl | hm
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hguards_sub (.imp p q) X hm)
  have hImp_sub : InfProof r (towerOmega d0) K (A.neg :: Γ') := by
    refine inf_mono_tower rules (d1 := d1) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)) ?_
    refine weaken_rank rules (weaken_ctx rules hImp_inv ?_) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))
    intro X hX
    rcases List.mem_cons.mp hX with rfl | hx1
    · exact List.mem_cons_self
    · rcases List.mem_cons.mp hx1 with rfl | hx2
      · rw [hq_eq]
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      · exact List.mem_cons_of_mem _ hx2
  have hP_sub : InfProof r (towerOmega d0) K (A :: Γ') := by
    refine inf_mono_tower rules (d1 := d2) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)) ?_
    refine weaken_rank rules (weaken_ctx rules (hP env0' env1') ?_)
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))
    intro X hX
    rcases List.mem_cons.mp hX with rfl | hm
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hguards_sub p X hm)
  have hcutA : InfProof r (towerOmega (d0 + 1)) K Γ' :=
    inf_cut_tower rules (by omega) (d := d0) (by omega) (r' := l2Rank p)
      (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _))
      (RankLe_translateL2 p env0' env1') hP_sub hImp_sub
  have hN0 : InfProof r (towerOmega (d0 + 1)) K (.guardN true 0 :: .guardN false 1 :: Γ) :=
    inf_mono_tower rules (d1 := 1) (by omega) prove_N_zero
  have hcut0 : InfProof r (towerOmega (d0 + 2)) K (.guardN false 1 :: Γ) :=
    inf_cutN_tower rules (by omega) (d := d0 + 1) (by omega) hN0 hcutA
  have hN1 : InfProof r (towerOmega (d0 + 2)) K (.guardN true 1 :: Γ) :=
    inf_mono_tower rules (d1 := 2) (by omega) (prove_N_const rules (by omega) 1)
  exact inf_cutN_tower rules (by omega) (d := d0 + 2) (by omega) hN1 hcut0

/-- Universal number generalization (`Pi11CABI.gen0`). -/
theorem embed_gen0 [HydraRule] (rules : OrdRules) (x : Nat) {p : L2.Form} {r d K : Nat}
    (hK : 4 ≤ K) (_hd : 1 ≤ d)
    (hP : ∀ e0 e1, InfProof r (towerOmega d) K (translateL2 e0 e1 p :: EnvGuards p e0 e1))
    (env0 : PA.Env) (env1 : CodeSetEnv) :
    InfProof r (towerOmega (d + 2)) K
      (translateL2 env0 env1 (.all0 x p) :: EnvGuards (.all0 x p) env0 env1) := by
  refine inf_all0_tower rules (by omega) List.mem_cons_self (fun n => ?_)
  refine inf_or_tower rules (by omega) List.mem_cons_self ?_
  refine weaken_ctx rules (hP (env0.update x n) env1) ?_
  intro X hX
  rcases List.mem_cons.mp hX with rfl | hm
  · exact List.mem_cons_of_mem _ List.mem_cons_self
  · rcases List.mem_append.mp hm with hnum | hset
    · rcases List.mem_map.mp hnum with ⟨v, hv, rfl⟩
      by_cases hvx : v = x
      · subst hvx
        have heq : (env0.update v n) v = n := by simp [PA.Env.update]
        rw [heq]
        exact List.mem_cons_self
      · have heq : (env0.update x n) v = env0 v := by simp [PA.Env.update, hvx]
        rw [heq]
        have hv_all : v ∈ (L2.Form.all0 x p).freeNumVars :=
          List.mem_filter.mpr ⟨hv, bne_iff_ne.mpr hvx⟩
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (mem_envGuards_num hv_all))))
    · rcases List.mem_map.mp hset with ⟨Z, hZ, rfl⟩
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (mem_envGuards_set hZ))))

/-- Universal set generalization (`Pi11CABI.gen1`). -/
theorem embed_gen1 [HydraRule] (rules : OrdRules) (X : Nat) {p : L2.Form} {r d K : Nat}
    (hK : 4 ≤ K) (_hd : 1 ≤ d)
    (hP : ∀ e0 e1, InfProof r (towerOmega d) K (translateL2 e0 e1 p :: EnvGuards p e0 e1))
    (env0 : PA.Env) (env1 : CodeSetEnv) :
    InfProof r (towerOmega (d + 2)) K
      (translateL2 env0 env1 (.all1 X p) :: EnvGuards (.all1 X p) env0 env1) := by
  refine inf_all1_tower rules (by omega) List.mem_cons_self (fun S => ?_)
  refine inf_or_tower rules (by omega) List.mem_cons_self ?_
  refine weaken_ctx rules (hP env0 (env1.update X S)) ?_
  intro Y hY
  rcases List.mem_cons.mp hY with rfl | hm
  · exact List.mem_cons_of_mem _ List.mem_cons_self
  · rcases List.mem_append.mp hm with hnum | hset
    · rcases List.mem_map.mp hnum with ⟨v, hv, rfl⟩
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (mem_envGuards_num hv))))
    · rcases List.mem_map.mp hset with ⟨Z, hZ, rfl⟩
      by_cases hZX : Z = X
      · subst hZX
        have heq : (env1.update Z S) Z = S := by simp [CodeSetEnv.update]
        rw [heq]
        exact List.mem_cons_self
      · have heq : (env1.update X S) Z = env1 Z := by simp [CodeSetEnv.update, hZX]
        rw [heq]
        have hZ_all : Z ∈ (L2.Form.all1 X p).freeSetVars :=
          List.mem_filter.mpr ⟨hZ, bne_iff_ne.mpr hZX⟩
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (mem_envGuards_set hZ_all))))

/-! ## 3. Propositional & Quantifier Axioms -/

/-- `p → q → p` (`Pi11CABI.k1`). -/
theorem embed_k1 [HydraRule] (rules : OrdRules) (p q : L2.Form)
    (env0 : PA.Env) (env1 : CodeSetEnv) {r K : Nat} (hK : 4 ≤ K) :
    InfProof r (towerOmega (2 * l2Rank p + 3)) K
      (translateL2 env0 env1 (.imp p (.imp q p)) :: EnvGuards (.imp p (.imp q p)) env0 env1) := by
  refine inf_or_tower rules (by omega) List.mem_cons_self ?_
  refine inf_or_tower rules (by omega) (List.mem_cons_of_mem _ List.mem_cons_self) ?_
  exact taut_l2 rules p env0 env1 (by omega)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    (List.mem_cons_of_mem _ List.mem_cons_self)

/-- `(p → q → r0) → (p → q) → p → r0` (`Pi11CABI.k2`). -/
theorem embed_k2 [HydraRule] (rules : OrdRules) (p q r0 : L2.Form)
    (env0 : PA.Env) (env1 : CodeSetEnv) {r K : Nat} (hK : 4 ≤ K) :
    InfProof r (towerOmega (2 * max (max (l2Rank p) (l2Rank q)) (l2Rank r0) + 7)) K
      (translateL2 env0 env1 (.imp (.imp p (.imp q r0)) (.imp (.imp p q) (.imp p r0))) ::
        EnvGuards (.imp (.imp p (.imp q r0)) (.imp (.imp p q) (.imp p r0))) env0 env1) := by
  let d0 := max (max (l2Rank p) (l2Rank q)) (l2Rank r0)
  let P := translateL2 env0 env1 p
  let Q := translateL2 env0 env1 q
  let R := translateL2 env0 env1 r0
  have heq : translateL2 env0 env1 (.imp (.imp p (.imp q r0)) (.imp (.imp p q) (.imp p r0))) =
      .or (.and P (.and Q R.neg)) (.or (.and P Q.neg) (.or P.neg R)) := by
    simp [translateL2, InfForm.neg, InfForm.neg_neg, P, Q, R]
  rw [heq]
  refine inf_or_tower rules (by omega) List.mem_cons_self ?_
  refine inf_or_tower rules (by omega) (List.mem_cons_of_mem _ List.mem_cons_self) ?_
  refine inf_or_tower rules (by omega) (List.mem_cons_of_mem _ List.mem_cons_self) ?_
  -- Head context: `P.neg :: R :: .or P.neg R :: .and P Q.neg :: ... :: .and P (.and Q R.neg) :: ...`
  refine inf_and_tower rules (by omega) (d := 2 * d0 + 3) (by omega)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self)))) ?_ ?_
  · exact inf_mono_tower rules (d1 := 2 * l2Rank p + 1)
      (by have : l2Rank p ≤ d0 := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _); omega)
      (taut_l2 rules p env0 env1 (by omega)
        (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self)
  · refine inf_and_tower rules (by omega) (d := 2 * d0 + 2) (by omega) List.mem_cons_self ?_ ?_
    · refine inf_and_tower rules (by omega) (d := 2 * d0 + 1) (by omega)
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self)))) ?_ ?_
      · exact inf_mono_tower rules (d1 := 2 * l2Rank p + 1)
          (by have : l2Rank p ≤ d0 := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _); omega)
          (taut_l2 rules p env0 env1 (by omega)
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
            List.mem_cons_self)
      · exact inf_mono_tower rules (d1 := 2 * l2Rank q + 1)
          (by have : l2Rank q ≤ d0 := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _); omega)
          (taut_l2 rules q env0 env1 (by omega)
            List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self))
    · exact inf_mono_tower rules (d1 := 2 * l2Rank r0 + 1)
        (by have : l2Rank r0 ≤ d0 := Nat.le_max_right _ _; omega)
        (taut_l2 rules r0 env0 env1 (by omega) List.mem_cons_self
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))

/-- `(¬q → ¬p) → p → q` (`Pi11CABI.k3`). -/
theorem embed_k3 [HydraRule] (rules : OrdRules) (p q : L2.Form)
    (env0 : PA.Env) (env1 : CodeSetEnv) {r K : Nat} (hK : 4 ≤ K) :
    InfProof r (towerOmega (2 * max (l2Rank p) (l2Rank q) + 4)) K
      (translateL2 env0 env1 (.imp (.imp (.neg q) (.neg p)) (.imp p q)) ::
        EnvGuards (.imp (.imp (.neg q) (.neg p)) (.imp p q)) env0 env1) := by
  let d0 := max (l2Rank p) (l2Rank q)
  let P := translateL2 env0 env1 p
  let Q := translateL2 env0 env1 q
  have heq : translateL2 env0 env1 (.imp (.imp (.neg q) (.neg p)) (.imp p q)) =
      .or (.and Q.neg P) (.or P.neg Q) := by
    simp [translateL2, InfForm.neg, InfForm.neg_neg, P, Q]
  rw [heq]
  refine inf_or_tower rules (by omega) List.mem_cons_self ?_
  refine inf_or_tower rules (by omega) (List.mem_cons_of_mem _ List.mem_cons_self) ?_
  refine inf_and_tower rules (by omega) (d := 2 * d0 + 1) (by omega)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) ?_ ?_
  · exact inf_mono_tower rules (d1 := 2 * l2Rank q + 1)
      (by have : l2Rank q ≤ d0 := Nat.le_max_right _ _; omega)
      (taut_l2 rules q env0 env1 (by omega)
        List.mem_cons_self (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  · exact inf_mono_tower rules (d1 := 2 * l2Rank p + 1)
      (by have : l2Rank p ≤ d0 := Nat.le_max_left _ _; omega)
      (taut_l2 rules p env0 env1 (by omega)
        (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self)

/-- `∀⁰ x (p → q) → ∀⁰ x p → ∀⁰ x q` (`Pi11CABI.all0Dist`). -/
theorem embed_all0Dist [HydraRule] (rules : OrdRules) (x : Nat) (p q : L2.Form)
    (env0 : PA.Env) (env1 : CodeSetEnv) {r K : Nat} (hK : 4 ≤ K) :
    InfProof r (towerOmega (2 * max (l2Rank p) (l2Rank q) + 10)) K
      (translateL2 env0 env1 (.imp (.all0 x (.imp p q)) (.imp (.all0 x p) (.all0 x q))) ::
        EnvGuards (.imp (.all0 x (.imp p q)) (.imp (.all0 x p) (.all0 x q))) env0 env1) := by
  let d0 := max (l2Rank p) (l2Rank q)
  let P : Nat → InfForm := fun n => translateL2 (env0.update x n) env1 p
  let Q : Nat → InfForm := fun n => translateL2 (env0.update x n) env1 q
  let A : InfForm := .ex0 (fun n => .and (.guardN true n) (.and (P n) (Q n).neg))
  let B : InfForm := .ex0 (fun n => .and (.guardN true n) (P n).neg)
  let C : InfForm := .all0 (fun n => .or (.guardN false n) (Q n))
  have heq : translateL2 env0 env1 (.imp (.all0 x (.imp p q)) (.imp (.all0 x p) (.all0 x q))) =
      .or A (.or B C) := by
    simp only [translateL2, InfForm.neg, Bool.not_false, InfForm.neg_neg]
    rfl
  rw [heq]
  refine inf_or_tower rules (by omega) List.mem_cons_self ?_
  refine inf_or_tower rules (by omega) (List.mem_cons_of_mem _ List.mem_cons_self) ?_
  refine inf_all0_tower rules (by omega) (List.mem_cons_of_mem _ List.mem_cons_self) (fun n => ?_)
  refine inf_or_tower rules (by omega) List.mem_cons_self ?_
  refine inf_ex0_tower rules (d := 2 * d0 + 5) n (by omega)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))) ?_
  refine inf_and_tower rules (by omega) (d := 2 * d0 + 4) (by omega) List.mem_cons_self ?_ ?_
  · exact .axN (hasOmega_towerOmega (by omega)) List.mem_cons_self
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  · refine inf_and_tower rules (by omega) (d := 2 * d0 + 3) (by omega) List.mem_cons_self ?_ ?_
    · refine inf_mono_tower rules (d1 := 2 * l2Rank p + 3)
        (by have : l2Rank p ≤ d0 := Nat.le_max_left _ _; omega) ?_
      refine inf_ex0_tower rules (d := 2 * l2Rank p + 2) n (by omega)
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))) ?_
      refine inf_and_tower rules (by omega) (d := 2 * l2Rank p + 1) (by omega) List.mem_cons_self ?_ ?_
      · exact .axN (hasOmega_towerOmega (by omega)) List.mem_cons_self
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
      · exact taut_l2 rules p (env0.update x n) env1 (by omega)
          List.mem_cons_self (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    · exact inf_mono_tower rules (d1 := 2 * l2Rank q + 1)
        (by have : l2Rank q ≤ d0 := Nat.le_max_right _ _; omega)
        (taut_l2 rules q (env0.update x n) env1 (by omega)
          List.mem_cons_self
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ List.mem_cons_self)))))

/-- `p → ∀⁰ x p` when `x ∉ p.freeNumVars` (`Pi11CABI.all0Vacuous`). -/
theorem embed_all0Vacuous [HydraRule] (rules : OrdRules) (x : Nat) (p : L2.Form) (hx : x ∉ p.freeNumVars)
    (env0 : PA.Env) (env1 : CodeSetEnv) {r K : Nat} (hK : 4 ≤ K) :
    InfProof r (towerOmega (2 * l2Rank p + 4)) K
      (translateL2 env0 env1 (.imp p (.all0 x p)) :: EnvGuards (.imp p (.all0 x p)) env0 env1) := by
  refine inf_or_tower rules (by omega) List.mem_cons_self ?_
  refine inf_all0_tower rules (by omega) (List.mem_cons_of_mem _ List.mem_cons_self) (fun n => ?_)
  refine inf_or_tower rules (by omega) List.mem_cons_self ?_
  have hcongr : translateL2 (env0.update x n) env1 p = translateL2 env0 env1 p :=
    translateL2_congr p (fun v hv => by
      have hvx : v ≠ x := fun hh => hx (hh ▸ hv)
      simp [PA.Env.update, hvx]) (fun _ _ => rfl)
  rw [hcongr]
  exact taut_l2 rules p env0 env1 (by omega)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    (List.mem_cons_of_mem _ List.mem_cons_self)

private theorem term_vars_subst (t s : PA.Term) (x : Nat) :
    x ∈ t.vars → ∀ v ∈ s.vars, v ∈ (t.subst x s).vars := by
  induction t with
  | var j =>
    intro hx v hv
    simp only [PA.Term.vars, List.mem_singleton] at hx
    subst hx
    simpa [PA.Term.subst] using hv
  | zero => intro hx; nomatch hx
  | succ t ih => exact ih
  | add t u iht ihu =>
    intro hx v hv
    simp only [PA.Term.vars, PA.Term.subst, List.mem_append] at hx ⊢
    rcases hx with ht | hu
    · exact .inl (iht ht v hv)
    · exact .inr (ihu hu v hv)
  | mul t u iht ihu =>
    intro hx v hv
    simp only [PA.Term.vars, PA.Term.subst, List.mem_append] at hx ⊢
    rcases hx with ht | hu
    · exact .inl (iht ht v hv)
    · exact .inr (ihu hu v hv)

theorem vars_sub_subst0 [HydraRule] : (p : L2.Form) → {x : Nat} → {t : PA.Term} →
    x ∈ p.freeNumVars → L2.SafeSubst0 x t p →
    ∀ v ∈ t.vars, v ∈ (p.subst0 x t).freeNumVars
  | .eq u w, x, t, hx, _, v, hv => by
    simp only [L2.Form.freeNumVars, L2.Form.subst0, List.mem_append] at hx ⊢
    rcases hx with hu | hw
    · exact .inl (term_vars_subst u t x hu v hv)
    · exact .inr (term_vars_subst w t x hw v hv)
  | .lt u w, x, t, hx, _, v, hv => by
    simp only [L2.Form.freeNumVars, L2.Form.subst0, List.mem_append] at hx ⊢
    rcases hx with hu | hw
    · exact .inl (term_vars_subst u t x hu v hv)
    · exact .inr (term_vars_subst w t x hw v hv)
  | .mem u _, x, t, hx, _, v, hv =>
    term_vars_subst u t x hx v hv
  | .neg p, x, t, hx, hs, v, hv =>
    vars_sub_subst0 p hx hs v hv
  | .imp p q, x, t, hx, ⟨hp, hq⟩, v, hv => by
    simp only [L2.Form.freeNumVars, L2.Form.subst0, List.mem_append] at hx ⊢
    rcases hx with hxp | hxq
    · exact .inl (vars_sub_subst0 p hxp hp v hv)
    · exact .inr (vars_sub_subst0 q hxq hq v hv)
  | .all0 y p, x, t, hx, hs, v, hv => by
    simp only [L2.Form.freeNumVars, List.mem_filter, bne_iff_ne] at hx
    rcases hx with ⟨hxp, hxy⟩
    have hyx : y ≠ x := Ne.symm hxy
    rcases hs with rfl | ⟨hynot, hsp⟩
    · exact absurd rfl hyx
    · simp only [L2.Form.subst0, hyx, ↓reduceIte, L2.Form.freeNumVars, List.mem_filter, bne_iff_ne]
      exact ⟨vars_sub_subst0 p hxp hsp v hv, fun hvy => hynot (hvy ▸ hv)⟩
  | .all1 _ p, x, t, hx, hs, v, hv =>
    vars_sub_subst0 p hx hs v hv

/-- `∀⁰ x p → p[x := t]` (`Pi11CABI.all0Elim`). -/
theorem embed_all0Elim [HydraRule] (rules : OrdRules) (x : Nat) (t : PA.Term) (p : L2.Form)
    (hs : L2.SafeSubst0 x t p) (env0 : PA.Env) (env1 : CodeSetEnv) {r K : Nat} (hK : 4 ≤ K) :
    InfProof r (towerOmega (max (2 * l2Rank p + 1) (termTower t) + 3)) K
      (translateL2 env0 env1 (.imp (.all0 x p) (p.subst0 x t)) ::
        EnvGuards (.imp (.all0 x p) (p.subst0 x t)) env0 env1) := by
  let d0 := max (2 * l2Rank p + 1) (termTower t)
  have hd0_pos : 1 ≤ d0 := by omega
  have heq : translateL2 env0 env1 (.imp (.all0 x p) (p.subst0 x t)) =
      .or (.ex0 (fun n => .and (.guardN true n) (translateL2 (env0.update x n) env1 p).neg))
        (translateL2 (env0.update x (t.eval env0)) env1 p) := by
    simp [translateL2, InfForm.neg, translateL2_subst0 p env0 env1 hs]
  rw [heq]
  refine inf_or_tower rules (by omega) List.mem_cons_self ?_
  by_cases hx : x ∈ p.freeNumVars
  · refine inf_ex0_tower rules (d := d0 + 1) (t.eval env0) (by omega) List.mem_cons_self ?_
    refine inf_and_tower rules (by omega) (d := d0) hd0_pos List.mem_cons_self ?_ ?_
    · refine inf_mono_tower rules (d1 := termTower t) (Nat.le_max_right _ _) ?_
      refine prove_N_term rules (by omega) env0 t (fun v hv => ?_)
      have hv_subst : v ∈ (p.subst0 x t).freeNumVars := vars_sub_subst0 p hx hs v hv
      have hv_imp : v ∈ (L2.Form.imp (.all0 x p) (p.subst0 x t)).freeNumVars := by
        simp [L2.Form.freeNumVars, hv_subst]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (mem_envGuards_num hv_imp))))
    · exact inf_mono_tower rules (d1 := 2 * l2Rank p + 1) (Nat.le_max_left _ _)
        (taut_l2 rules p (env0.update x (t.eval env0)) env1 (by omega)
          List.mem_cons_self
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  · have hcongr0 : translateL2 (env0.update x 0) env1 p = translateL2 env0 env1 p :=
      translateL2_congr p (fun v hv => by
        have hvx : v ≠ x := fun hh => hx (hh ▸ hv)
        simp [PA.Env.update, hvx]) (fun _ _ => rfl)
    have hcongrt : translateL2 (env0.update x (t.eval env0)) env1 p = translateL2 env0 env1 p :=
      translateL2_congr p (fun v hv => by
        have hvx : v ≠ x := fun hh => hx (hh ▸ hv)
        simp [PA.Env.update, hvx]) (fun _ _ => rfl)
    refine inf_ex0_tower rules (d := d0 + 1) 0 (by omega) List.mem_cons_self ?_
    refine inf_and_tower rules (by omega) (d := d0) hd0_pos List.mem_cons_self ?_ ?_
    · exact inf_mono_tower rules (d1 := 1) (by omega) prove_N_zero
    · rw [hcongr0, hcongrt]
      exact inf_mono_tower rules (d1 := 2 * l2Rank p + 1) (Nat.le_max_left _ _)
        (taut_l2 rules p env0 env1 (by omega)
          List.mem_cons_self
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))

/-- `∀¹ X (p → q) → ∀¹ X p → ∀¹ X q` (`Pi11CABI.all1Dist`). -/
theorem embed_all1Dist [HydraRule] (rules : OrdRules) (X : Nat) (p q : L2.Form)
    (env0 : PA.Env) (env1 : CodeSetEnv) {r K : Nat} (hK : 4 ≤ K) :
    InfProof r (towerOmega (2 * max (l2Rank p) (l2Rank q) + 10)) K
      (translateL2 env0 env1 (.imp (.all1 X (.imp p q)) (.imp (.all1 X p) (.all1 X q))) ::
        EnvGuards (.imp (.all1 X (.imp p q)) (.imp (.all1 X p) (.all1 X q))) env0 env1) := by
  let d0 := max (l2Rank p) (l2Rank q)
  let P : SetCode → InfForm := fun S => translateL2 env0 (env1.update X S) p
  let Q : SetCode → InfForm := fun S => translateL2 env0 (env1.update X S) q
  let A : InfForm := .ex1 (fun S => .and (.guardN true (stg S)) (.and (P S) (Q S).neg))
  let B : InfForm := .ex1 (fun S => .and (.guardN true (stg S)) (P S).neg)
  let C : InfForm := .all1 (fun S => .or (.guardN false (stg S)) (Q S))
  have heq : translateL2 env0 env1 (.imp (.all1 X (.imp p q)) (.imp (.all1 X p) (.all1 X q))) =
      .or A (.or B C) := by
    simp only [translateL2, InfForm.neg, Bool.not_false, InfForm.neg_neg]
    rfl
  rw [heq]
  refine inf_or_tower rules (by omega) List.mem_cons_self ?_
  refine inf_or_tower rules (by omega) (List.mem_cons_of_mem _ List.mem_cons_self) ?_
  refine inf_all1_tower rules (by omega) (List.mem_cons_of_mem _ List.mem_cons_self) (fun S => ?_)
  refine inf_or_tower rules (by omega) List.mem_cons_self ?_
  refine inf_ex1_tower rules (d := 2 * d0 + 5) S (by omega)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))) ?_
  refine inf_and_tower rules (by omega) (d := 2 * d0 + 4) (by omega) List.mem_cons_self ?_ ?_
  · exact .axN (hasOmega_towerOmega (by omega)) List.mem_cons_self
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  · refine inf_and_tower rules (by omega) (d := 2 * d0 + 3) (by omega) List.mem_cons_self ?_ ?_
    · refine inf_mono_tower rules (d1 := 2 * l2Rank p + 3)
        (by have : l2Rank p ≤ d0 := Nat.le_max_left _ _; omega) ?_
      refine inf_ex1_tower rules (d := 2 * l2Rank p + 2) S (by omega)
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))) ?_
      refine inf_and_tower rules (by omega) (d := 2 * l2Rank p + 1) (by omega) List.mem_cons_self ?_ ?_
      · exact .axN (hasOmega_towerOmega (by omega)) List.mem_cons_self
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
      · exact taut_l2 rules p env0 (env1.update X S) (by omega)
          List.mem_cons_self (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    · exact inf_mono_tower rules (d1 := 2 * l2Rank q + 1)
        (by have : l2Rank q ≤ d0 := Nat.le_max_right _ _; omega)
        (taut_l2 rules q env0 (env1.update X S) (by omega)
          List.mem_cons_self
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ List.mem_cons_self)))))

/-- `p → ∀¹ X p` when `X ∉ p.freeSetVars` (`Pi11CABI.all1Vacuous`). -/
theorem embed_all1Vacuous [HydraRule] (rules : OrdRules) (X : Nat) (p : L2.Form) (hX : X ∉ p.freeSetVars)
    (env0 : PA.Env) (env1 : CodeSetEnv) {r K : Nat} (hK : 4 ≤ K) :
    InfProof r (towerOmega (2 * l2Rank p + 4)) K
      (translateL2 env0 env1 (.imp p (.all1 X p)) :: EnvGuards (.imp p (.all1 X p)) env0 env1) := by
  refine inf_or_tower rules (by omega) List.mem_cons_self ?_
  refine inf_all1_tower rules (by omega) (List.mem_cons_of_mem _ List.mem_cons_self) (fun S => ?_)
  refine inf_or_tower rules (by omega) List.mem_cons_self ?_
  have hcongr : translateL2 env0 (env1.update X S) p = translateL2 env0 env1 p :=
    translateL2_congr p (fun _ _ => rfl) (fun Z hZ => by
      have hZX : Z ≠ X := fun hh => hX (hh ▸ hZ)
      simp [CodeSetEnv.update, hZX])
  rw [hcongr]
  exact taut_l2 rules p env0 env1 (by omega)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    (List.mem_cons_of_mem _ List.mem_cons_self)

theorem var_mem_subst1 : (p : L2.Form) → {X Y : Nat} →
    X ∈ p.freeSetVars → L2.SafeSubst1 X Y p → Y ∈ (p.subst1 X Y).freeSetVars
  | .eq _ _, _, _, hX, _ => nomatch hX
  | .lt _ _, _, _, hX, _ => nomatch hX
  | .mem _ Z, X, Y, hX, _ => by
    simp only [L2.Form.freeSetVars, List.mem_singleton] at hX
    subst hX
    simp [L2.Form.subst1, L2.Form.freeSetVars]
  | .neg p, X, Y, hX, hs => var_mem_subst1 p hX hs
  | .imp p q, X, Y, hX, ⟨hp, hq⟩ => by
    simp only [L2.Form.freeSetVars, L2.Form.subst1, List.mem_append] at hX ⊢
    rcases hX with hXp | hXq
    · exact .inl (var_mem_subst1 p hXp hp)
    · exact .inr (var_mem_subst1 q hXq hq)
  | .all0 _ p, X, Y, hX, hs => var_mem_subst1 p hX hs
  | .all1 Z p, X, Y, hX, hs => by
    simp only [L2.Form.freeSetVars, List.mem_filter, bne_iff_ne] at hX
    rcases hX with ⟨hXp, hXZ⟩
    have hZX : Z ≠ X := Ne.symm hXZ
    rcases hs with rfl | ⟨hZY, hsp⟩
    · exact absurd rfl hZX
    · simp only [L2.Form.subst1, hZX, ↓reduceIte, L2.Form.freeSetVars, List.mem_filter, bne_iff_ne]
      exact ⟨var_mem_subst1 p hXp hsp, Ne.symm hZY⟩

/-- `∀¹ X p → p[X := Y]` (`Pi11CABI.all1Elim`). -/
theorem embed_all1Elim [HydraRule] (rules : OrdRules) (X Y : Nat) (p : L2.Form)
    (hs : L2.SafeSubst1 X Y p) (env0 : PA.Env) (env1 : CodeSetEnv) {r K : Nat} (hK : 4 ≤ K) :
    InfProof r (towerOmega (2 * l2Rank p + 5)) K
      (translateL2 env0 env1 (.imp (.all1 X p) (p.subst1 X Y)) ::
        EnvGuards (.imp (.all1 X p) (p.subst1 X Y)) env0 env1) := by
  have heq : translateL2 env0 env1 (.imp (.all1 X p) (p.subst1 X Y)) =
      .or (.ex1 (fun S => .and (.guardN true (stg S)) (translateL2 env0 (env1.update X S) p).neg))
        (translateL2 env0 (env1.update X (env1 Y)) p) := by
    simp [translateL2, InfForm.neg, translateL2_subst1 p env0 env1 hs]
  rw [heq]
  refine inf_or_tower rules (by omega) List.mem_cons_self ?_
  by_cases hX : X ∈ p.freeSetVars
  · refine inf_ex1_tower rules (d := 2 * l2Rank p + 3) (env1 Y) (by omega) List.mem_cons_self ?_
    refine inf_and_tower rules (by omega) (d := 2 * l2Rank p + 2) (by omega) List.mem_cons_self ?_ ?_
    · have hY_subst : Y ∈ (p.subst1 X Y).freeSetVars := var_mem_subst1 p hX hs
      have hY_imp : Y ∈ (L2.Form.imp (.all1 X p) (p.subst1 X Y)).freeSetVars := by
        simp [L2.Form.freeSetVars, hY_subst]
      exact .axN (hasOmega_towerOmega (by omega)) List.mem_cons_self
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (mem_envGuards_set hY_imp))))))
    · exact inf_mono_tower rules (d1 := 2 * l2Rank p + 1) (by omega)
        (taut_l2 rules p env0 (env1.update X (env1 Y)) (by omega)
          List.mem_cons_self
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  · have hcongr0 : translateL2 env0 (env1.update X .empty) p = translateL2 env0 env1 p :=
      translateL2_congr p (fun _ _ => rfl) (fun Z hZ => by
        have hZX : Z ≠ X := fun hh => hX (hh ▸ hZ)
        simp [CodeSetEnv.update, hZX])
    have hcongrY : translateL2 env0 (env1.update X (env1 Y)) p = translateL2 env0 env1 p :=
      translateL2_congr p (fun _ _ => rfl) (fun Z hZ => by
        have hZX : Z ≠ X := fun hh => hX (hh ▸ hZ)
        simp [CodeSetEnv.update, hZX])
    refine inf_ex1_tower rules (d := 2 * l2Rank p + 3) .empty (by omega) List.mem_cons_self ?_
    refine inf_and_tower rules (by omega) (d := 2 * l2Rank p + 2) (by omega) List.mem_cons_self ?_ ?_
    · have hstg : stg SetCode.empty = 1 := rfl
      rw [hstg]
      exact inf_mono_tower rules (d1 := 2) (by omega) (prove_N_const rules (by omega) 1)
    · rw [hcongr0, hcongrY]
      exact inf_mono_tower rules (d1 := 2 * l2Rank p + 1) (by omega)
        (taut_l2 rules p env0 env1 (by omega)
          List.mem_cons_self
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))

/-! ## 4. Equality & First-Order `PA` Axioms -/

/-- `t = t` (`Pi11CABI.eqRefl`). -/
theorem embed_eqRefl [HydraRule] (t : PA.Term)
    (env0 : PA.Env) (env1 : CodeSetEnv) {r K : Nat} (_hK : 4 ≤ K) :
    InfProof r (towerOmega 1) K
      (translateL2 env0 env1 (.eq t t) :: EnvGuards (.eq t t) env0 env1) := by
  have heq : translateL2 env0 env1 (.eq t t) = .lit true := by simp [translateL2]
  rw [heq]
  exact .axLit (hasOmega_towerOmega (by omega)) List.mem_cons_self

/-- `t = u → p[x := t] → p[x := u]` (`Pi11CABI.eqSubst`). -/
theorem embed_eqSubst [HydraRule] (rules : OrdRules) (x : Nat) (t u : PA.Term) (p : L2.Form)
    (ht : L2.SafeSubst0 x t p) (hu : L2.SafeSubst0 x u p)
    (env0 : PA.Env) (env1 : CodeSetEnv) {r K : Nat} (hK : 4 ≤ K) :
    InfProof r (towerOmega (2 * l2Rank p + 3)) K
      (translateL2 env0 env1 (.imp (.eq t u) (.imp (p.subst0 x t) (p.subst0 x u))) ::
        EnvGuards (.imp (.eq t u) (.imp (p.subst0 x t) (p.subst0 x u))) env0 env1) := by
  refine inf_or_tower rules (by omega) List.mem_cons_self ?_
  refine inf_or_tower rules (by omega) (List.mem_cons_of_mem _ List.mem_cons_self) ?_
  by_cases heq : t.eval env0 = u.eval env0
  · have hsub : translateL2 env0 env1 (p.subst0 x t) = translateL2 env0 env1 (p.subst0 x u) := by
      rw [translateL2_subst0 p env0 env1 ht, translateL2_subst0 p env0 env1 hu, heq]
    have hrank : RankLe (l2Rank p) (translateL2 env0 env1 (p.subst0 x u)) := by
      rw [translateL2_subst0 p env0 env1 hu]
      exact RankLe_translateL2 p _ env1
    rw [hsub]
    exact tautology rules hrank (by omega)
      List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
  · have hlit : (translateL2 env0 env1 (.eq t u)).neg = .lit true := by
      simp [translateL2, InfForm.neg, heq]
    exact .axLit (hasOmega_towerOmega (by omega))
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (by rw [← hlit]; exact List.mem_cons_self)))

/-- `¬(S t = 0)` (`Pi11CABI.pa1`). -/
theorem embed_pa1 [HydraRule] (t : PA.Term)
    (env0 : PA.Env) (env1 : CodeSetEnv) {r K : Nat} (_hK : 4 ≤ K) :
    InfProof r (towerOmega 1) K
      (translateL2 env0 env1 (.neg (.eq (.succ t) .zero)) ::
        EnvGuards (.neg (.eq (.succ t) .zero)) env0 env1) := by
  have heq : translateL2 env0 env1 (.neg (.eq (.succ t) .zero)) = .lit true := by
    simp [translateL2, InfForm.neg, PA.Term.eval]
  rw [heq]
  exact .axLit (hasOmega_towerOmega (by omega)) List.mem_cons_self

/-- `S t = S u → t = u` (`Pi11CABI.pa2`). -/
theorem embed_pa2 [HydraRule] (rules : OrdRules) (t u : PA.Term)
    (env0 : PA.Env) (env1 : CodeSetEnv) {r K : Nat} (hK : 4 ≤ K) :
    InfProof r (towerOmega 2) K
      (translateL2 env0 env1 (.imp (.eq (.succ t) (.succ u)) (.eq t u)) ::
        EnvGuards (.imp (.eq (.succ t) (.succ u)) (.eq t u)) env0 env1) := by
  refine inf_or_tower rules (by omega) List.mem_cons_self ?_
  by_cases heq : t.eval env0 = u.eval env0
  · have hlit : translateL2 env0 env1 (.eq t u) = .lit true := by simp [translateL2, heq]
    exact .axLit (hasOmega_towerOmega (by omega))
      (List.mem_cons_of_mem _ (by rw [← hlit]; exact List.mem_cons_self))
  · have hlit : (translateL2 env0 env1 (.eq (.succ t) (.succ u))).neg = .lit true := by
      simp [translateL2, InfForm.neg, PA.Term.eval, heq]
    exact .axLit (hasOmega_towerOmega (by omega))
      (by rw [← hlit]; exact List.mem_cons_self)

/-- `t + 0 = t` (`Pi11CABI.pa3`). -/
theorem embed_pa3 [HydraRule] (t : PA.Term)
    (env0 : PA.Env) (env1 : CodeSetEnv) {r K : Nat} (_hK : 4 ≤ K) :
    InfProof r (towerOmega 1) K
      (translateL2 env0 env1 (.eq (.add t .zero) t) ::
        EnvGuards (.eq (.add t .zero) t) env0 env1) := by
  have heq : translateL2 env0 env1 (.eq (.add t .zero) t) = .lit true := by
    simp [translateL2, PA.Term.eval]
  rw [heq]
  exact .axLit (hasOmega_towerOmega (by omega)) List.mem_cons_self

/-- `t + S u = S (t + u)` (`Pi11CABI.pa4`). -/
theorem embed_pa4 [HydraRule] (t u : PA.Term)
    (env0 : PA.Env) (env1 : CodeSetEnv) {r K : Nat} (_hK : 4 ≤ K) :
    InfProof r (towerOmega 1) K
      (translateL2 env0 env1 (.eq (.add t (.succ u)) (.succ (.add t u))) ::
        EnvGuards (.eq (.add t (.succ u)) (.succ (.add t u))) env0 env1) := by
  have heq : translateL2 env0 env1 (.eq (.add t (.succ u)) (.succ (.add t u))) = .lit true := by
    simp [translateL2, PA.Term.eval, Nat.add_assoc]
  rw [heq]
  exact .axLit (hasOmega_towerOmega (by omega)) List.mem_cons_self

/-- `t * 0 = 0` (`Pi11CABI.pa5`). -/
theorem embed_pa5 [HydraRule] (t : PA.Term)
    (env0 : PA.Env) (env1 : CodeSetEnv) {r K : Nat} (_hK : 4 ≤ K) :
    InfProof r (towerOmega 1) K
      (translateL2 env0 env1 (.eq (.mul t .zero) .zero) ::
        EnvGuards (.eq (.mul t .zero) .zero) env0 env1) := by
  have heq : translateL2 env0 env1 (.eq (.mul t .zero) .zero) = .lit true := by
    simp [translateL2, PA.Term.eval]
  rw [heq]
  exact .axLit (hasOmega_towerOmega (by omega)) List.mem_cons_self

/-- `t * S u = (t * u) + t` (`Pi11CABI.pa6`). -/
theorem embed_pa6 [HydraRule] (t u : PA.Term)
    (env0 : PA.Env) (env1 : CodeSetEnv) {r K : Nat} (_hK : 4 ≤ K) :
    InfProof r (towerOmega 1) K
      (translateL2 env0 env1 (.eq (.mul t (.succ u)) (.add (.mul t u) t)) ::
        EnvGuards (.eq (.mul t (.succ u)) (.add (.mul t u) t)) env0 env1) := by
  have heq : translateL2 env0 env1 (.eq (.mul t (.succ u)) (.add (.mul t u) t)) = .lit true := by
    simp [translateL2, PA.Term.eval, Nat.mul_succ]
  rw [heq]
  exact .axLit (hasOmega_towerOmega (by omega)) List.mem_cons_self

/-- `¬(t < 0)` (`Pi11CABI.ltZero`). -/
theorem embed_ltZero [HydraRule] (t : PA.Term)
    (env0 : PA.Env) (env1 : CodeSetEnv) {r K : Nat} (_hK : 4 ≤ K) :
    InfProof r (towerOmega 1) K
      (translateL2 env0 env1 (.neg (.lt t .zero)) ::
        EnvGuards (.neg (.lt t .zero)) env0 env1) := by
  have heq : translateL2 env0 env1 (.neg (.lt t .zero)) = .lit true := by
    simp [translateL2, InfForm.neg, PA.Term.eval]
  rw [heq]
  exact .axLit (hasOmega_towerOmega (by omega)) List.mem_cons_self

/-- `t < S u ↔ (t < u ∨ t = u)` (`Pi11CABI.ltSucc`). -/
theorem embed_ltSucc [HydraRule] (rules : OrdRules) (t u : PA.Term)
    (env0 : PA.Env) (env1 : CodeSetEnv) {r K : Nat} (hK : 4 ≤ K) :
    InfProof r (towerOmega 4) K
      (translateL2 env0 env1 (.iff (.lt t (.succ u)) (.or (.lt t u) (.eq t u))) ::
        EnvGuards (.iff (.lt t (.succ u)) (.or (.lt t u) (.eq t u))) env0 env1) := by
  let b1 := decide (t.eval env0 < u.eval env0 + 1)
  let b2 := decide (t.eval env0 < u.eval env0)
  let b3 := decide (t.eval env0 = u.eval env0)
  have heq : translateL2 env0 env1 (.iff (.lt t (.succ u)) (.or (.lt t u) (.eq t u))) =
      .and (.or (.lit (!b1)) (.or (.lit b2) (.lit b3)))
           (.or (.and (.lit (!b2)) (.lit (!b3))) (.lit b1)) := by
    simp only [L2.Form.iff, L2.Form.and, L2.Form.or, translateL2, InfForm.neg, PA.Term.eval,
      Bool.not_not]
    rfl
  rw [heq]
  refine inf_and_tower rules (by omega) (d := 3) (by omega) List.mem_cons_self ?_ ?_
  · refine inf_or_tower rules (by omega) List.mem_cons_self ?_
    refine inf_or_tower rules (by omega) (List.mem_cons_of_mem _ List.mem_cons_self) ?_
    by_cases h1 : t.eval env0 < u.eval env0 + 1
    · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h1) with hlt | hEq
      · have hb2 : b2 = true := decide_eq_true hlt
        exact .axLit (hasOmega_towerOmega (by omega))
          (by rw [← hb2]; exact List.mem_cons_self)
      · have hb3 : b3 = true := decide_eq_true hEq
        exact .axLit (hasOmega_towerOmega (by omega))
          (List.mem_cons_of_mem _ (by rw [← hb3]; exact List.mem_cons_self))
    · have hb1 : (!b1) = true := by simp [b1, h1]
      exact .axLit (hasOmega_towerOmega (by omega))
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (by rw [← hb1]; exact List.mem_cons_self)))
  · refine inf_or_tower rules (by omega) List.mem_cons_self ?_
    by_cases h1 : t.eval env0 < u.eval env0 + 1
    · have hb1 : b1 = true := decide_eq_true h1
      exact .axLit (hasOmega_towerOmega (by omega))
        (List.mem_cons_of_mem _ (by rw [← hb1]; exact List.mem_cons_self))
    · have h2 : ¬ (t.eval env0 < u.eval env0) := by omega
      have h3 : t.eval env0 ≠ u.eval env0 := by omega
      have hb2 : (!b2) = true := by simp [b2, h2]
      have hb3 : (!b3) = true := by simp [b3, h3]
      refine inf_and_tower rules (by omega) (d := 1) (by omega) List.mem_cons_self ?_ ?_
      · exact .axLit (hasOmega_towerOmega (by omega))
          (by rw [← hb2]; exact List.mem_cons_self)
      · exact .axLit (hasOmega_towerOmega (by omega))
          (by rw [← hb3]; exact List.mem_cons_self)

end BuchholzOrdinals.ProofTheory
