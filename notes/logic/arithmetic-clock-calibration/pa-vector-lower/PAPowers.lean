import PACompose
import PAWeight
/-! A uniform finite PA(P) certificate at each finite power of omega.
The syntax generator, standard interpretation and canonical CNF
isomorphism are separate declarations. -/
set_option autoImplicit false
namespace PALogic.Spec.PA.Unary.Fib

namespace Powers

open Aperture.Bridge BeeperPA.Ordinal Remap

def stage : Nat → Record
  | 0 => Record.start
  | n+1 => (stage n).next

def program (n : Nat) : PR 2 := (stage n).r
def formula (n : Nat) : PA.Form := (stage n).e
def build (n : Nat) : Cert (TI (formula n)) := (stage n).proof

theorem proved (n : Nat) : Derives (TI (formula n)) := certificate.mp ⟨build n⟩
theorem names (n : Nat) : Clean (formula n) := (stage n).named
theorem linear (n : Nat) : Code.Linear (program n) := (stage n).law

theorem binary (n y x : Nat) :
    test (program n) y x = 0 ∨ test (program n) y x = 1 := by
  cases n with
  | zero =>
    change test Code.natLT y x = 0 ∨ test Code.natLT y x = 1
    unfold test Code.natLT
    rw [Aperture.Code.runLt]
    change (if y < x then 1 else 0) = 0 ∨ (if y < x then 1 else 0) = 1
    split <;> simp
  | succ i => exact Code.bit (program i) y x

theorem measures (n : Nat) (ρ : Env) :
    (formula n).holds ρ ↔ test (program n) (ρ 0) (ρ 1) = 1 := by
  refine ((stage n).agree ρ).trans ?_
  change test (program n) (ρ 0) (ρ 1) ≠ 0 ↔ _
  rcases binary n (ρ 0) (ρ 1) with v|v <;> simp [v]

def earlier (n : Nat) : Unary.Edge := fun y x => decide (test (program n) y x = 1)

theorem directed (n : Nat) (ρ : Env) : Directed (earlier n) (formula n) ρ := by
  intro x y h
  rw [measures]
  exact of_decide_eq_true h

theorem wf (n : Nat) : WellFounded (fun y x => earlier n y x = true) :=
  noDescent (proved n) (directed n (fun _ => 0))

def sheet : (n : Nat) → Chart.Sheet (program n) (E0.tau (n+2))
  | 0 => Chart.first
  | n+1 => Chart.power (linear n) (sheet n)

def mark (n : Nat) : Nat → E0 := (sheet n).label

theorem exactRank (n : Nat) :
    (∀ i, mark n i < E0.tau (n+2)) ∧
    (∀ a, a < E0.tau (n+2) → ∃ i, mark n i = a) ∧
    (∀ i j, mark n i = mark n j → i = j) ∧
    (∀ y x, earlier n y x = true ↔ mark n y < mark n x) ∧
    (∀ ρ : Env, (formula n).holds ρ ↔ mark n (ρ 0) < mark n (ρ 1)) := by
  refine ⟨(sheet n).bound,(sheet n).onto,
    fun _ _ l => Chart.sameLabel (linear n) (sheet n) l,?_,
    fun ρ => ((stage n).agree ρ).trans ((sheet n).order _ _)⟩
  intro y x
  rw [earlier,decide_eq_true_eq]
  refine Iff.trans ?_ ((sheet n).order _ _)
  unfold Code.Old
  rcases binary n y x with v|v <;> simp [v]

def height : RawE0 → Nat
  | .zero => 0
  | .cons i _ => height i + 1

theorem covers (a : E0) : a < E0.tau (height a.val + 2) := by
  suffices ∀ w : RawE0, RawE0.ltb w (E0.tau (height w+2)).val = true from this a.val
  intro w
  induction w with
  | zero => rfl
  | cons t u h _ => exact Rank.left u .zero h

theorem cofinal (a : E0) :
    ∃ n i, mark n i = a ∧ Derives (TI (formula n)) := by
  obtain ⟨i,e⟩ := (sheet _).onto _ (covers a)
  exact ⟨_,i,e,proved _⟩

#print axioms build
#print axioms proved
#print axioms measures
#print axioms exactRank
#print axioms cofinal
end Powers
end PALogic.Spec.PA.Unary.Fib
