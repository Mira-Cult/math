import BuchholzOrdinals.ProofTheory.Pi11CA

/-!
# Full Embedding of `Π¹₁-CA + BI` into Infinitary Proof Trees (`§4.10`–`§4.13`)

Combines:
- Propositional, quantifier, equality, and `PA` axioms plus `mp` / `gen0` / `gen1`
  (`HilbertAxioms.lean`)
- Full `L2` mathematical induction `embed_ind` and full `L2` Bar Induction `embed_bi`
  (`GuardN.lean`)
- Full `Π¹₁` comprehension `embed_pi11_ca` (`SearchTreeSound.lean`, `FailBranch.lean`,
  `Pi11CA.lean`)

to embed arbitrary classical Hilbert derivations `d : Pi11CABI.Derives p` into
`InfProof r (towerOmega m) K (translateL2 env0 env1 p :: EnvGuards p env0 env1)` for
finite cut-rank ceiling `r` and finite `ω`-tower height `m`.
-/
set_option autoImplicit false

namespace BuchholzOrdinals.ProofTheory

open PALogic.Spec
open L2Logic
open BuchholzOrdinals
open BuchholzOrdinals.Ordinal

/-- `EnvGuards`-specialized wrapper for full `L2` mathematical induction (`embed_ind`). -/
theorem embed_ind_guards [HydraRule] (rules : OrdRules) (x : Nat) (p : L2.Form)
    (h0 : L2.SafeSubst0 x .zero p) (hs : L2.SafeSubst0 x (.succ (.var x)) p)
    (env0 : PA.Env) (env1 : CodeSetEnv) {r K : Nat} (hK : 4 ≤ K) :
    InfProof r (towerOmega (2 * l2Rank p + 12)) K
      (translateL2 env0 env1 (L2.inductionAx x p) :: EnvGuards (L2.inductionAx x p) env0 env1) :=
  embed_ind rules x p h0 hs env0 env1 (by omega) List.mem_cons_self

/-- `EnvGuards`-specialized wrapper for full `L2` Bar Induction (`embed_bi`). -/
theorem embed_bi_guards [HydraRule] (rules : OrdRules)
    (prec : L2.Form) (yVar xVar XVar : Nat) (ψ : L2.Form)
    (harith : L2.IsArith prec) (hyx : yVar ≠ xVar)
    (hX : XVar ∉ prec.freeSetVars) (hy : yVar ∉ ψ.freeNumVars)
    (hs : L2.SafeSubst0 xVar (.var yVar) ψ)
    (env0 : PA.Env) (env1 : CodeSetEnv) {r K : Nat}
    (hr : l2Rank prec + l2Rank ψ + 6 < r) (hK : 4 ≤ K) :
    InfProof r (towerOmega (2 * (l2Rank prec + l2Rank ψ) + 24)) K
      (translateL2 env0 env1 (L2.biAx prec yVar xVar XVar ψ) ::
        EnvGuards (L2.biAx prec yVar xVar XVar ψ) env0 env1) :=
  embed_bi rules prec yVar xVar XVar ψ harith hyx hX hy hs env0 env1 hK hr List.mem_cons_self
    (fun _ hZ => List.mem_cons_of_mem _ (mem_envGuards_set hZ))

/-- Uniform `K ≥ 4` embedding of any `Pi11CABI.Derives p` derivation into `InfProof`. -/
theorem embed_derives_uniform [HydraRule] (rules : OrdRules) {p : L2.Form}
    (d : Pi11CABI.Derives p) :
    ∃ r m : Nat, 1 ≤ m ∧
      ∀ {K : Nat}, 4 ≤ K → ∀ (env0 : PA.Env) (env1 : CodeSetEnv),
        InfProof r (towerOmega m) K (translateL2 env0 env1 p :: EnvGuards p env0 env1) := by
  induction d with
  | @mp p1 _ _ _ ihImp ihP =>
    obtain ⟨r1, m1, hm1, hImp⟩ := ihImp
    obtain ⟨r2, m2, hm2, hP⟩ := ihP
    exact ⟨max (max r1 r2) (l2Rank p1 + 1), max (max m1 m2) 3 + 3, by omega,
      fun hK env0 env1 => embed_mp rules hK hm1 hm2 (hImp hK) (hP hK) env0 env1⟩
  | gen0 x _ ih =>
    obtain ⟨r1, m1, hm1, hP⟩ := ih
    exact ⟨r1, m1 + 2, by omega, fun hK env0 env1 => embed_gen0 rules x hK hm1 (hP hK) env0 env1⟩
  | gen1 X _ ih =>
    obtain ⟨r1, m1, hm1, hP⟩ := ih
    exact ⟨r1, m1 + 2, by omega, fun hK env0 env1 => embed_gen1 rules X hK hm1 (hP hK) env0 env1⟩
  | k1 p q =>
    exact ⟨0, 2 * l2Rank p + 3, by omega, fun hK env0 env1 => embed_k1 rules p q env0 env1 hK⟩
  | k2 p q r0 =>
    exact ⟨0, 2 * max (max (l2Rank p) (l2Rank q)) (l2Rank r0) + 7, by omega,
      fun hK env0 env1 => embed_k2 rules p q r0 env0 env1 hK⟩
  | k3 p q =>
    exact ⟨0, 2 * max (l2Rank p) (l2Rank q) + 4, by omega,
      fun hK env0 env1 => embed_k3 rules p q env0 env1 hK⟩
  | all0Dist x p q =>
    exact ⟨0, 2 * max (l2Rank p) (l2Rank q) + 10, by omega,
      fun hK env0 env1 => embed_all0Dist rules x p q env0 env1 hK⟩
  | all0Vacuous x p hx =>
    exact ⟨0, 2 * l2Rank p + 4, by omega,
      fun hK env0 env1 => embed_all0Vacuous rules x p hx env0 env1 hK⟩
  | all0Elim x t p hs =>
    exact ⟨0, max (2 * l2Rank p + 1) (termTower t) + 3, by omega,
      fun hK env0 env1 => embed_all0Elim rules x t p hs env0 env1 hK⟩
  | all1Dist X p q =>
    exact ⟨0, 2 * max (l2Rank p) (l2Rank q) + 10, by omega,
      fun hK env0 env1 => embed_all1Dist rules X p q env0 env1 hK⟩
  | all1Vacuous X p hX =>
    exact ⟨0, 2 * l2Rank p + 4, by omega,
      fun hK env0 env1 => embed_all1Vacuous rules X p hX env0 env1 hK⟩
  | all1Elim X Y p hs =>
    exact ⟨0, 2 * l2Rank p + 5, by omega,
      fun hK env0 env1 => embed_all1Elim rules X Y p hs env0 env1 hK⟩
  | eqRefl t =>
    exact ⟨0, 1, by omega, fun hK env0 env1 => embed_eqRefl t env0 env1 hK⟩
  | eqSubst x t u p ht hu =>
    exact ⟨0, 2 * l2Rank p + 3, by omega,
      fun hK env0 env1 => embed_eqSubst rules x t u p ht hu env0 env1 hK⟩
  | pa1 t =>
    exact ⟨0, 1, by omega, fun hK env0 env1 => embed_pa1 t env0 env1 hK⟩
  | pa2 t u =>
    exact ⟨0, 2, by omega, fun hK env0 env1 => embed_pa2 rules t u env0 env1 hK⟩
  | pa3 t =>
    exact ⟨0, 1, by omega, fun hK env0 env1 => embed_pa3 t env0 env1 hK⟩
  | pa4 t u =>
    exact ⟨0, 1, by omega, fun hK env0 env1 => embed_pa4 t u env0 env1 hK⟩
  | pa5 t =>
    exact ⟨0, 1, by omega, fun hK env0 env1 => embed_pa5 t env0 env1 hK⟩
  | pa6 t u =>
    exact ⟨0, 1, by omega, fun hK env0 env1 => embed_pa6 t u env0 env1 hK⟩
  | ltZero t =>
    exact ⟨0, 1, by omega, fun hK env0 env1 => embed_ltZero t env0 env1 hK⟩
  | ltSucc t u =>
    exact ⟨0, 4, by omega, fun hK env0 env1 => embed_ltSucc rules t u env0 env1 hK⟩
  | ind x p h0 hs =>
    exact ⟨0, 2 * l2Rank p + 12, by omega,
      fun hK env0 env1 => embed_ind_guards rules x p h0 hs env0 env1 hK⟩
  | pi11_ca xVar XVar YVar α harith hne hfresh =>
    exact ⟨max (l2Rank α + 7) 13, pi11CATower α + 14, by omega,
      fun hK env0 env1 =>
        embed_pi11_ca rules xVar XVar YVar α harith hne hfresh env0 env1 (Nat.le_refl _) hK⟩
  | bi prec yVar xVar XVar ψ harith hyx hX hy hs =>
    exact ⟨l2Rank prec + l2Rank ψ + 7, 2 * (l2Rank prec + l2Rank ψ) + 24, by omega,
      fun hK env0 env1 =>
        embed_bi_guards rules prec yVar xVar XVar ψ harith hyx hX hy hs env0 env1 (by omega) hK⟩

/-- Top-level embedding of `Pi11CABI.Derives` into `InfProof` below `towerOmega m`. -/
theorem embed_derives [HydraRule] (rules : OrdRules) {p : L2.Form}
    (d : Pi11CABI.Derives p) :
    ∃ r m K : Nat, 1 ≤ m ∧ 4 ≤ K ∧
      ∀ (env0 : PA.Env) (env1 : CodeSetEnv),
        InfProof r (towerOmega m) K (translateL2 env0 env1 p :: EnvGuards p env0 env1) := by
  obtain ⟨r, m, hm, h⟩ := embed_derives_uniform rules d
  exact ⟨r, m, 4, hm, Nat.le_refl 4, h (Nat.le_refl 4)⟩

end BuchholzOrdinals.ProofTheory
