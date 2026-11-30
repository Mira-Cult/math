import BuchholzOrdinals.Ordinal.HydraEngine
import BuchholzOrdinals.ProofTheory.Bounding
import L2Logic.Controls

/-!
# Master `BuchholzOrdinals` Engine: Parametric `Π¹₁-CA + BI` Bounding & Independence

Combines:
- `BuchholzOrdinals.Ordinal.Growth.ordRules` (`[BuchholzLicense] : OrdRules`),
- `BuchholzOrdinals.Ordinal.HydraEngine` (`sim_beeps_infinitely_often`,
  `sim_beeps_infinitely_many_times`, `sim_exceeds_cTower_often`, `sim_exceeds_cTower_manyTimes`),
- `BuchholzOrdinals.ProofTheory.Bounding` (`pi11_cabi_extract_pi02`,
  `pi11_cabi_extract_infinitely_often`, `pi11_cabi_extract_infinitely_many_times`),
- `PALogic.MarkedTrace` (`markedBeepAtForm_term_exact`, `markedSeenByForm_term_exact`), and
- `L2Logic.Controls` (`pa_embeds_in_pi11_cabi`, `infiniteMarkedBeepingSentence_exact`,
  `infiniteMarkedBeepingManyTimesSentence_exact`, `notEventuallySilentMarkedSentence_exact`,
  `pi11_cabi_derives_notEventuallySilent_iff`, `pi11_cabi_not_derives_neg_infiniteMarkedBeeping`,
  `pi11_cabi_not_derives_neg_infiniteMarkedBeepingManyTimes`, `pi11_cabi_sound`)

to establish once and for all, generically for EVERY `[BuchholzLicense]`:
1. Machine-independent `Π¹₁-CA + BI` `Π⁰₂` witness bounding (`pi11_cabi_pi02_bounded`).
2. Generic infinite-beeping, standard-model truth, `Π¹₁-CA + BI` independence, and `PA`
   unprovability (`SimulatesBuchholzHydra.*`) for any Turing machine simulating a
   licensed Buchholz Hydra.
-/
set_option autoImplicit false

namespace BuchholzOrdinals

open PALogic.Spec
open L2Logic

/-! ## 1. Machine-Independent `Π¹₁-CA + BI` `Π⁰₂` Witness Bounding -/

/-- Every `Π¹₁-CA + BI`-provable `Π⁰₂` sentence `∀ x, ∃ y, Q(x, y)` with `IsBoundedBody 1 Q`
    has witness `y` bounded by `Ordinal.R (Ordinal.cTower r) (max K (2 * N + 2))` for fixed
    `r K : Nat`, uniformly for every `[BuchholzLicense]`. -/
theorem pi11_cabi_pi02_bounded [BuchholzLicense]
    {Q : PA.Form}
    (hQ : ProofTheory.IsBoundedBody 1 Q)
    (hd : Pi11CABI.Derives (L2.ofPA (.all 0 (.ex 1 Q)))) :
    ∃ r K : Nat, ∀ N : Nat, ∃ t : Nat,
      2 * t + 2 < Ordinal.R (Ordinal.cTower r) (max K (2 * N + 2)) ∧
      Q.holds (PA.Env.update (PA.Env.update (fun _ => 0) 0 N) 1 t) :=
  ProofTheory.pi11_cabi_extract_pi02 Ordinal.ordRules hQ hd

/-! ## 2. Generic Hydra-Simulation Infinite Beeping & Independence (`SimulatesBuchholzHydra.*`) -/

namespace SimulatesBuchholzHydra

/-- `M` fires `(qMark, symMark)` at arbitrarily large step numbers. -/
theorem beepsInfinitelyOften [BuchholzLicense]
    {M : Machine} {qMark : Nat} {symMark : Bool}
    (sim : SimulatesBuchholzHydra M qMark symMark) :
    MarkedBeepsInfinitelyOften M qMark symMark :=
  Ordinal.sim_beeps_infinitely_often sim

/-- `M` accumulates arbitrarily many firings of `(qMark, symMark)`. -/
theorem beepsInfinitelyManyTimes [BuchholzLicense]
    {M : Machine} {qMark : Nat} {symMark : Bool}
    (sim : SimulatesBuchholzHydra M qMark symMark) :
    MarkedBeepsInfinitelyManyTimes M qMark symMark :=
  Ordinal.sim_beeps_infinitely_many_times sim

/-- Standard-model truth of `infiniteMarkedBeepingSentence`. -/
theorem infinitelyOften_sentence_true [BuchholzLicense]
    {M : Machine} {qMark : Nat} {symMark : Bool}
    (sim : SimulatesBuchholzHydra M qMark symMark) :
    L2.SentenceTrue (infiniteMarkedBeepingSentence M qMark symMark) :=
  (infiniteMarkedBeepingSentence_exact M qMark symMark).mpr (beepsInfinitelyOften sim)

/-- Standard-model truth of `infiniteMarkedBeepingManyTimesSentence`. -/
theorem infinitelyManyTimes_sentence_true [BuchholzLicense]
    {M : Machine} {qMark : Nat} {symMark : Bool}
    (sim : SimulatesBuchholzHydra M qMark symMark) :
    L2.SentenceTrue (infiniteMarkedBeepingManyTimesSentence M qMark symMark) :=
  (infiniteMarkedBeepingManyTimesSentence_exact M qMark symMark).mpr (beepsInfinitelyManyTimes sim)

/-- Standard-model truth of `notEventuallySilentMarkedSentence`. -/
theorem notEventuallySilent_sentence_true [BuchholzLicense]
    {M : Machine} {qMark : Nat} {symMark : Bool}
    (sim : SimulatesBuchholzHydra M qMark symMark) :
    L2.SentenceTrue (notEventuallySilentMarkedSentence M qMark symMark) :=
  (notEventuallySilentMarkedSentence_exact M qMark symMark).mpr (beepsInfinitelyOften sim)

/-- `Π¹₁-CA + BI` cannot prove `infiniteMarkedBeepingSentence M qMark symMark`. -/
theorem pi11_cabi_not_derives_infinitely_often [BuchholzLicense]
    {M : Machine} {qMark : Nat} {symMark : Bool}
    (sim : SimulatesBuchholzHydra M qMark symMark) :
    ¬ Pi11CABI.Derives (infiniteMarkedBeepingSentence M qMark symMark) := by
  intro hder
  obtain ⟨r, K, hall⟩ := ProofTheory.pi11_cabi_extract_infinitely_often Ordinal.ordRules hder
  apply Ordinal.sim_exceeds_cTower_often sim r K
  intro N
  obtain ⟨t, hbound, hholds⟩ := hall N
  let env : PA.Env := PA.Env.update (PA.Env.update (fun _ => 0) 0 N) 1 t
  rw [PALogic.PATrace.and_holds] at hholds
  obtain ⟨hle, hbeep⟩ := hholds
  have hN_le_t : N ≤ t := by
    change (PA.Term.var 0).eval env < (PA.Term.succ (.var 1)).eval env at hle
    simp [PA.Term.eval, env, PA.Env.update] at hle
    omega
  have hbeep' : MarkedBeepAt M qMark symMark t := by
    have h := (PALogic.MarkedPATrace.markedBeepAtForm_term_exact M qMark symMark (.var 1)
      (by simp [PA.Term.vars]) env).mp hbeep
    simpa [env, PA.Term.eval, PA.Env.update] using h
  exact ⟨t, hN_le_t, hbound, hbeep'⟩

/-- `Π¹₁-CA + BI` cannot prove `infiniteMarkedBeepingManyTimesSentence M qMark symMark`. -/
theorem pi11_cabi_not_derives_infinitely_many_times [BuchholzLicense]
    {M : Machine} {qMark : Nat} {symMark : Bool}
    (sim : SimulatesBuchholzHydra M qMark symMark) :
    ¬ Pi11CABI.Derives (infiniteMarkedBeepingManyTimesSentence M qMark symMark) := by
  intro hder
  obtain ⟨r, K, hall⟩ := ProofTheory.pi11_cabi_extract_infinitely_many_times Ordinal.ordRules hder
  apply Ordinal.sim_exceeds_cTower_manyTimes sim r K
  intro n
  obtain ⟨t, hbound, hholds⟩ := hall n
  let env : PA.Env := PA.Env.update (PA.Env.update (fun _ => 0) 0 n) 1 t
  have hseen : n < markedBeepCount M qMark symMark t := by
    have h := (PALogic.MarkedPATrace.markedSeenByForm_term_exact M qMark symMark (.var 0) (.var 1)
      (by simp [PA.Term.vars]) (by simp [PA.Term.vars]) env).mp hholds
    simpa [env, PA.Term.eval, PA.Env.update] using h
  exact ⟨t, hbound, hseen⟩

/-- `Π¹₁-CA + BI` cannot prove `notEventuallySilentMarkedSentence M qMark symMark`. -/
theorem pi11_cabi_not_derives_notEventuallySilent [BuchholzLicense]
    {M : Machine} {qMark : Nat} {symMark : Bool}
    (sim : SimulatesBuchholzHydra M qMark symMark) :
    ¬ Pi11CABI.Derives (notEventuallySilentMarkedSentence M qMark symMark) := by
  intro hder
  exact pi11_cabi_not_derives_infinitely_often sim
    ((pi11_cabi_derives_notEventuallySilent_iff M qMark symMark).mp hder)

/-- `Π¹₁-CA + BI` cannot refute `infiniteMarkedBeepingSentence M qMark symMark`. -/
theorem pi11_cabi_not_derives_neg_infinitely_often [BuchholzLicense]
    {M : Machine} {qMark : Nat} {symMark : Bool}
    (sim : SimulatesBuchholzHydra M qMark symMark) :
    ¬ Pi11CABI.Derives (.neg (infiniteMarkedBeepingSentence M qMark symMark)) :=
  pi11_cabi_not_derives_neg_infiniteMarkedBeeping M qMark symMark (beepsInfinitelyOften sim)

/-- `Π¹₁-CA + BI` cannot refute `infiniteMarkedBeepingManyTimesSentence M qMark symMark`. -/
theorem pi11_cabi_not_derives_neg_infinitely_many_times [BuchholzLicense]
    {M : Machine} {qMark : Nat} {symMark : Bool}
    (sim : SimulatesBuchholzHydra M qMark symMark) :
    ¬ Pi11CABI.Derives (.neg (infiniteMarkedBeepingManyTimesSentence M qMark symMark)) :=
  pi11_cabi_not_derives_neg_infiniteMarkedBeepingManyTimes M qMark symMark
    (beepsInfinitelyManyTimes sim)

/-- `Π¹₁-CA + BI` cannot refute `notEventuallySilentMarkedSentence M qMark symMark`. -/
theorem pi11_cabi_not_derives_neg_notEventuallySilent [BuchholzLicense]
    {M : Machine} {qMark : Nat} {symMark : Bool}
    (sim : SimulatesBuchholzHydra M qMark symMark) :
    ¬ Pi11CABI.Derives (.neg (notEventuallySilentMarkedSentence M qMark symMark)) := by
  intro hder
  have htrue := notEventuallySilent_sentence_true sim (fun _ => 0) (fun _ _ => False)
  exact pi11_cabi_sound hder (fun _ => 0) (fun _ _ => False) htrue

/-- Full two-sided `Π¹₁-CA + BI` independence of `infiniteMarkedBeepingSentence`. -/
theorem pi11_cabi_independent_infinitely_often [BuchholzLicense]
    {M : Machine} {qMark : Nat} {symMark : Bool}
    (sim : SimulatesBuchholzHydra M qMark symMark) :
    ¬ Pi11CABI.Derives (infiniteMarkedBeepingSentence M qMark symMark) ∧
    ¬ Pi11CABI.Derives (.neg (infiniteMarkedBeepingSentence M qMark symMark)) :=
  ⟨pi11_cabi_not_derives_infinitely_often sim,
   pi11_cabi_not_derives_neg_infinitely_often sim⟩

/-- Full two-sided `Π¹₁-CA + BI` independence of `infiniteMarkedBeepingManyTimesSentence`. -/
theorem pi11_cabi_independent_infinitely_many_times [BuchholzLicense]
    {M : Machine} {qMark : Nat} {symMark : Bool}
    (sim : SimulatesBuchholzHydra M qMark symMark) :
    ¬ Pi11CABI.Derives (infiniteMarkedBeepingManyTimesSentence M qMark symMark) ∧
    ¬ Pi11CABI.Derives (.neg (infiniteMarkedBeepingManyTimesSentence M qMark symMark)) :=
  ⟨pi11_cabi_not_derives_infinitely_many_times sim,
   pi11_cabi_not_derives_neg_infinitely_many_times sim⟩

/-- Full two-sided `Π¹₁-CA + BI` independence of `notEventuallySilentMarkedSentence`. -/
theorem pi11_cabi_independent_notEventuallySilent [BuchholzLicense]
    {M : Machine} {qMark : Nat} {symMark : Bool}
    (sim : SimulatesBuchholzHydra M qMark symMark) :
    ¬ Pi11CABI.Derives (notEventuallySilentMarkedSentence M qMark symMark) ∧
    ¬ Pi11CABI.Derives (.neg (notEventuallySilentMarkedSentence M qMark symMark)) :=
  ⟨pi11_cabi_not_derives_notEventuallySilent sim,
   pi11_cabi_not_derives_neg_notEventuallySilent sim⟩

/-- First-order `PA` cannot prove `markedBeepsInfinitelyOftenForm M qMark symMark`. -/
theorem pa_not_derives_infinitely_often [BuchholzLicense]
    {M : Machine} {qMark : Nat} {symMark : Bool}
    (sim : SimulatesBuchholzHydra M qMark symMark) :
    ¬ PA.Derives (markedBeepsInfinitelyOftenForm M qMark symMark) := by
  intro hpa
  exact pi11_cabi_not_derives_infinitely_often sim (pa_embeds_in_pi11_cabi hpa)

/-- First-order `PA` cannot prove `markedBeepsInfinitelyManyTimesForm M qMark symMark`. -/
theorem pa_not_derives_infinitely_many_times [BuchholzLicense]
    {M : Machine} {qMark : Nat} {symMark : Bool}
    (sim : SimulatesBuchholzHydra M qMark symMark) :
    ¬ PA.Derives (markedBeepsInfinitelyManyTimesForm M qMark symMark) := by
  intro hpa
  exact pi11_cabi_not_derives_infinitely_many_times sim (pa_embeds_in_pi11_cabi hpa)

/-- First-order `PA` cannot prove `markedNotEventuallySilentForm M qMark symMark`. -/
theorem pa_not_derives_notEventuallySilent [BuchholzLicense]
    {M : Machine} {qMark : Nat} {symMark : Bool}
    (sim : SimulatesBuchholzHydra M qMark symMark) :
    ¬ PA.Derives (markedNotEventuallySilentForm M qMark symMark) := by
  intro hpa
  exact pi11_cabi_not_derives_notEventuallySilent sim (pa_embeds_in_pi11_cabi hpa)

end SimulatesBuchholzHydra

end BuchholzOrdinals
