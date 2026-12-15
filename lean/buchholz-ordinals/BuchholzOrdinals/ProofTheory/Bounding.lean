import BuchholzOrdinals.ProofTheory.Embed
import BuchholzOrdinals.ProofTheory.ArithSound

/-!
# Top-Level `Π¹₁-CA + BI` Proof-Theoretic Bounding & Witness Extraction (`§4.14`)

Chains:
1. `embed_derives_uniform` (`Embed.lean`): embeds any `Pi11CABI.Derives p` proof into
   `InfProof r (towerOmega m) 4` with `EnvGuards`.
2. `elim_default_envGuards`: discharges `EnvGuards` at the ground valuation
   `env0 = (fun _ => 0)`, `env1 = (fun _ => .empty)` using `prove_N_zero` and `prove_N_const`.
3. `cut_elim` (`CutElim.lean`): eliminates all cuts down to `r = 0` at height
   `iterDOm r (towerOmega m') = towerOmega (m' + r)`.
4. `extract_pi02_from_infProof0` (`ArithSound.lean`): collapses and extracts explicit number
   witnesses bounded by `R (cTower r_out) (max K (2 * N + 2))` for `Π⁰₂` sentences with
   `IsBoundedBody` matrices, including both `infiniteMarkedBeepingSentence` and
   `infiniteMarkedBeepingManyTimesSentence`.
-/
set_option autoImplicit false

namespace BuchholzOrdinals.ProofTheory

open PALogic.Spec
open L2Logic
open BuchholzOrdinals
open BuchholzOrdinals.Ordinal

/-- Eliminates `EnvGuards` at the default ground environment `(fun _ => 0)` and
    `(fun _ => SetCode.empty)` by cutting `N(0)` and `N(1)`. -/
theorem elim_default_envGuards [HydraRule] (rules : OrdRules) {r d K : Nat}
    (hK : 4 ≤ K) (_hd : 1 ≤ d) {p : L2.Form}
    (h : InfProof r (towerOmega d) K
      (translateL2 (fun _ => 0) (fun _ => .empty) p ::
        EnvGuards p (fun _ => 0) (fun _ => .empty))) :
    InfProof r (towerOmega (max d 2 + 2)) K
      [translateL2 (fun _ => 0) (fun _ => .empty) p] := by
  let F := translateL2 (fun _ => 0) (fun _ => .empty) p
  let d0 := max d 2
  have hd0_ge2 : 2 ≤ d0 := Nat.le_max_right d 2
  have hSub : SubCtx (F :: EnvGuards p (fun _ => 0) (fun _ => .empty))
      [.guardN false 0, .guardN false 1, F] := by
    intro X hX
    rcases List.mem_cons.mp hX with rfl | hmem
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · rcases List.mem_append.mp hmem with hnum | hset
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hnum
        exact List.mem_cons_self
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hset
        exact List.mem_cons_of_mem _ List.mem_cons_self
  have hWeak : InfProof r (towerOmega d0) K [.guardN false 0, .guardN false 1, F] :=
    inf_mono_tower rules (Nat.le_max_left d 2) (weaken_ctx rules h hSub)
  have hN0 : InfProof r (towerOmega d0) K [.guardN true 0, .guardN false 1, F] :=
    inf_mono_tower rules (d1 := 1) (by omega) prove_N_zero
  have hCut0 : InfProof r (towerOmega (d0 + 1)) K [.guardN false 1, F] :=
    inf_cutN_tower rules (by omega) (d := d0) (by omega) hN0 hWeak
  have hN1 : InfProof r (towerOmega (d0 + 1)) K [.guardN true 1, F] :=
    inf_mono_tower rules (d1 := 2) (by omega) (prove_N_const rules (by omega) 1)
  exact inf_cutN_tower rules (by omega) (d := d0 + 1) (by omega) hN1 hCut0

/-- General `Π⁰₂` witness-bounding theorem for `Pi11CABI.Derives (L2.ofPA (.all 0 (.ex 1 Q)))`
    whenever `IsBoundedBody 1 Q`. -/
theorem pi11_cabi_extract_pi02 [HydraRule] (rules : OrdRules) {Q : PA.Form}
    (hQ : IsBoundedBody 1 Q)
    (hd : Pi11CABI.Derives (L2.ofPA (.all 0 (.ex 1 Q)))) :
    ∃ r K : Nat, ∀ N : Nat, ∃ t : Nat,
      2 * t + 2 < R (cTower r) (max K (2 * N + 2)) ∧
      Q.holds (PA.Env.update (PA.Env.update (fun _ => 0) 0 N) 1 t) := by
  obtain ⟨r0, m0, hm0, hEmb⟩ := embed_derives_uniform rules hd
  let m1 := max m0 2 + 2
  have hClosed : InfProof r0 (towerOmega m1) 4
      [translateL2 (fun _ => 0) (fun _ => .empty) (L2.ofPA (.all 0 (.ex 1 Q)))] :=
    elim_default_envGuards rules (Nat.le_refl 4) hm0
      (hEmb (Nat.le_refl 4) (fun _ => 0) (fun _ => .empty))
  have hCutFree : InfProof 0 (towerOmega (m1 + r0)) 4
      [translateL2 (fun _ => 0) (fun _ => .empty) (L2.ofPA (.all 0 (.ex 1 Q)))] := by
    have hc := cut_elim rules r0 (by decide) hClosed
    rwa [iterDOm_towerOmega r0 m1] at hc
  refine ⟨m1 + r0, 5, ?_⟩
  exact extract_pi02_from_infProof0 rules (by omega) hQ hCutFree

/-- `IsBoundedBody 1` for the inner matrix `N ≤ t ∧ markedBeepAtForm M qMark symMark t` of
    `infiniteMarkedBeepingSentence`. -/
theorem isBoundedBody_markedBeepAt_and_le [HydraRule] (M : Machine) (qMark : Nat) (symMark : Bool) :
    IsBoundedBody 1
      (PA.Form.and (.le (.var 0) (.var 1)) (markedBeepAtForm M qMark symMark (.var 1))) :=
  .and (.lt (.var 0) (.succ (.var 1))) (isBoundedBody_markedBeepAt M qMark symMark)

/-- Proof-theoretic witness bound for `Π¹₁-CA + BI`-provable "beeps infinitely often"
    (`infiniteMarkedBeepingSentence`). -/
theorem pi11_cabi_extract_infinitely_often [HydraRule] (rules : OrdRules)
    {M : Machine} {qMark : Nat} {symMark : Bool}
    (h : Pi11CABI.Derives (infiniteMarkedBeepingSentence M qMark symMark)) :
    ∃ r K : Nat, ∀ N : Nat, ∃ t : Nat,
      2 * t + 2 < R (cTower r) (max K (2 * N + 2)) ∧
      (PA.Form.and (.le (.var 0) (.var 1))
        (markedBeepAtForm M qMark symMark (.var 1))).holds
        (PA.Env.update (PA.Env.update (fun _ => 0) 0 N) 1 t) :=
  pi11_cabi_extract_pi02 rules (isBoundedBody_markedBeepAt_and_le M qMark symMark) h

/-- Proof-theoretic witness bound for `Π¹₁-CA + BI`-provable "beeps infinitely many times"
    (`infiniteMarkedBeepingManyTimesSentence`). -/
theorem pi11_cabi_extract_infinitely_many_times [HydraRule] (rules : OrdRules)
    {M : Machine} {qMark : Nat} {symMark : Bool}
    (h : Pi11CABI.Derives (infiniteMarkedBeepingManyTimesSentence M qMark symMark)) :
    ∃ r K : Nat, ∀ n : Nat, ∃ t : Nat,
      2 * t + 2 < R (cTower r) (max K (2 * n + 2)) ∧
      (markedSeenByForm M qMark symMark (.var 0) (.var 1)).holds
        (PA.Env.update (PA.Env.update (fun _ => 0) 0 n) 1 t) :=
  pi11_cabi_extract_pi02 rules (isBoundedBody_markedSeenBy M qMark symMark) h

end BuchholzOrdinals.ProofTheory
