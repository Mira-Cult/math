import BuchholzOrdinals.HydraSpec

/-!
# `BuchholzLicense` Law Typeclass & Canonical Scoped Licenses

Separates the operational data (`HydraRule`) from the proof-theoretic / ordinal laws
(`BuchholzLicense`):
1. `capture_of_le`: every finite grade `v0 ≤ u` captures `.typed u` (guaranteeing external
   accessibility `W_n` pass-through only when `u < n`, and unconditional `D_0` capture).
2. `capture_even_iff`: on even proof-theoretic grades `2 * j` vs `2 * i`, capture holds iff
   `j ≤ i` (so `Ω_{i+1}` collapsing at `2 * j` works identically across strict `v0 ≤ u` and
   inclusive `v0 ≤ u + 1` capture rules).

Provides three canonical named `BuchholzLicense` instances, scoped in dedicated namespaces
so no global `HydraRule` / `BuchholzLicense` instance is forced upon downstream modules:
- `TextbookBuchholz.license`: unmodified Buchholz (1987) (`v0 ≤ u`, `bareKeepOne = false`).
- `InclusiveBuchholz.license`: inclusive capture (`v0 ≤ u + 1`, `bareKeepOne = false`).
- `StrictCondBare.license`: compact conditional-bare rule (`v0 ≤ u`, `bareKeepOne = true`)
  of `paired-detour59.tm`, `paired-context60.tm`, and `repacked60.tm`.
-/
set_option autoImplicit false

namespace BuchholzOrdinals

/-! ## 1. Law Typeclass `BuchholzLicense` and Generic Law Helpers -/

class BuchholzLicense extends HydraRule where
  capture_of_le    : ∀ (v0 u : Nat), v0 ≤ u → captureFin v0 u = true
  capture_even_iff : ∀ (j i : Nat), captureFin (2 * j) (2 * i) = decide (j ≤ i)

theorem captureFin_of_le [BuchholzLicense] {v0 u : Nat} (h : v0 ≤ u) :
    HydraRule.captureFin v0 u = true :=
  BuchholzLicense.capture_of_le v0 u h

theorem captureFin_zero [BuchholzLicense] (u : Nat) :
    HydraRule.captureFin 0 u = true :=
  BuchholzLicense.capture_of_le 0 u (Nat.zero_le u)

theorem lt_of_captureFin_false [BuchholzLicense] {v0 u : Nat}
    (h : HydraRule.captureFin v0 u = false) : u < v0 := by
  apply Nat.lt_of_not_ge
  intro hle
  rw [BuchholzLicense.capture_of_le v0 u hle] at h
  cases h

theorem captureFin_even_of_le [BuchholzLicense] {j i : Nat} (h : j ≤ i) :
    HydraRule.captureFin (2 * j) (2 * i) = true := by
  rw [BuchholzLicense.capture_even_iff j i]
  exact decide_eq_true h

theorem captureFin_even_of_lt [BuchholzLicense] {j i : Nat} (h : i < j) :
    HydraRule.captureFin (2 * j) (2 * i) = false := by
  rw [BuchholzLicense.capture_even_iff j i]
  exact decide_eq_false (Nat.not_le_of_gt h)

/-! ## 2. Canonical Scoped Licenses -/

namespace TextbookBuchholz

/-- Unmodified Buchholz (1987) rule (`captureFin v0 u := decide (v0 ≤ u)`, `bareKeepOne := false`). -/
scoped instance license : BuchholzLicense where
  captureFin v0 u := decide (v0 ≤ u)
  bareKeepOne := false
  capture_of_le _ _ h := decide_eq_true h
  capture_even_iff j i := by
    by_cases h : j ≤ i
    · have h2 : 2 * j ≤ 2 * i := by omega
      simp [h, h2]
    · have h2 : ¬ (2 * j ≤ 2 * i) := by omega
      simp [h, h2]

@[scoped simp] theorem captureFin_eq (v0 u : Nat) :
    @HydraRule.captureFin license.toHydraRule v0 u = decide (v0 ≤ u) := rfl

@[scoped simp] theorem bareKeepOne_eq :
    @HydraRule.bareKeepOne license.toHydraRule = false := rfl

end TextbookBuchholz

namespace InclusiveBuchholz

/-- Inclusive `v ≤ h` (`v0 ≤ u + 1`) capture rule from `INCLUSIVE.md` (`bareKeepOne := false`). -/
scoped instance license : BuchholzLicense where
  captureFin v0 u := decide (v0 ≤ u + 1)
  bareKeepOne := false
  capture_of_le _ _ h := decide_eq_true (Nat.le_trans h (Nat.le_succ _))
  capture_even_iff j i := by
    by_cases h : j ≤ i
    · have h2 : 2 * j ≤ 2 * i + 1 := by omega
      simp [h, h2]
    · have h2 : ¬ (2 * j ≤ 2 * i + 1) := by omega
      simp [h, h2]

@[scoped simp] theorem captureFin_eq (v0 u : Nat) :
    @HydraRule.captureFin license.toHydraRule v0 u = decide (v0 ≤ u + 1) := rfl

@[scoped simp] theorem bareKeepOne_eq :
    @HydraRule.bareKeepOne license.toHydraRule = false := rfl

end InclusiveBuchholz

namespace StrictCondBare

/-- Exact compact conditional-bare rule of `paired-detour59.tm`, `paired-context60.tm`,
    and `repacked60.tm` (`captureFin v0 u := decide (v0 ≤ u)`, `bareKeepOne := true`). -/
scoped instance license : BuchholzLicense where
  captureFin v0 u := decide (v0 ≤ u)
  bareKeepOne := true
  capture_of_le _ _ h := decide_eq_true h
  capture_even_iff j i := by
    by_cases h : j ≤ i
    · have h2 : 2 * j ≤ 2 * i := by omega
      simp [h, h2]
    · have h2 : ¬ (2 * j ≤ 2 * i) := by omega
      simp [h, h2]

@[scoped simp] theorem captureFin_eq (v0 u : Nat) :
    @HydraRule.captureFin license.toHydraRule v0 u = decide (v0 ≤ u) := rfl

@[scoped simp] theorem bareKeepOne_eq :
    @HydraRule.bareKeepOne license.toHydraRule = true := rfl

end StrictCondBare

end BuchholzOrdinals
