import LaverEmbeddingPeriods.TarskiCut
import LaverEmbeddingPeriods.UniformBound
import LaverEmbeddingPeriods.SupplierControls

/-! The hypotheses and the finite-slot correction are substantive. -/
set_option autoImplicit false
open LaverCopy.SetImage

namespace LaverCopy.Traces.Controls
open V

theorem trans_num (n : Nat) : Transitive mem (num n) := by
  intro x xn y yx
  cases x with
  | num i =>
    cases y with
    | num j => exact Nat.lt_trans (show j<i from yx) (show i<n from xn)
    | cut | extra => cases yx
  | cut | extra => cases xn

/-- D=N=3 is trivially elementary in itself. For A=2 and "x>parameter"
D itself bounds witnesses but no B∈D does. -/
theorem missing_residency :
    let p := Form.mem 1 0
    let D := num 3
    let A := num 2
    Elementary mem D D id ∧ WitnessBound mem D A D p ∧
    ¬ Sat mem D (fun _ => A) (uniform p) := by
  have aD : mem (num 2) (num 3) := Nat.lt_succ_self 2
  refine ⟨Elementary.id mem _,fun _ _ h => h,?_⟩
  intro sat
  obtain ⟨B,bD,bound⟩ := (uniform_code (trans_num 3) aD (.mem 1 0)).mp sat
  obtain ⟨x,xb,sx⟩ := bound (fun _ => num 1) (fun _ => Nat.lt_succ_self 1)
    ⟨num 2,aD,Nat.lt_succ_self 1⟩
  change mem (num 1) x at sx
  cases B with
  | num b =>
    cases x with
    | num j =>
      change b < 3 at bD
      change j < b at xb
      change 1 < j at sx
      omega
    | cut | extra => cases xb
  | cut | extra => cases bD

theorem num_up (n : Nat) : SetImage.Sub mem (num n) (num (n+1)) := by
  intro x xn
  cases x with
  | num j => exact Nat.lt_succ_of_lt (show j<n from xn)
  | cut | extra => cases xn

/-- Every finite prefix is low but no level bounds the assignment. -/
theorem finite_not_global :
    (∀ k, ∃ n, ∀ i, i ≤ k → mem (num i) (num n)) ∧
      ¬ ∃ n, ∀ i, mem (num i) (num n) := by
  have c (x : V) : mem x cut ↔ ∃ n, mem x (num n) := by
    rw [old]
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨i+1,Nat.lt_succ_self _⟩
    · rintro ⟨n,h⟩
      cases x with
      | num i => exact ⟨i,rfl⟩
      | cut | extra => cases h
  refine ⟨finite_support (U:=num) num_up c num (fun _ => True.intro),?_⟩
  rintro ⟨n,h⟩
  exact Nat.lt_irrefl n (h n)

#print axioms missing_residency
#print axioms finite_not_global

end LaverCopy.Traces.Controls
