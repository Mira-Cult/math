import GradedClocks.Internal.ApertureOracleSource

/-! Ordinary evaluation with one fixed oracle. Source adequacy can be
proved on this deterministic relation without constructing dialogues. -/
namespace Aperture.Pure.Oracle
open Descent

inductive Run (g : Stream) : Job → Data → Prop where
  | ret {i} {ρ : Env} : Run g (.run (.ret i) ρ) (ρ i)
  | lam {m ρ} : Run g (.run (.lam m) ρ) (.clos m ρ)
  | zero {ρ} : Run g (.run .zero ρ) (.num 0)
  | succ {i n} {ρ : Env} : ρ i = .num n → Run g (.run (.succ i) ρ) (.num (n+1))
  | call {i j y} {ρ : Env} :
      Run g (.invoke (ρ i) (ρ j)) y → Run g (.run (.call i j) ρ) y
  | bind {m b ρ x y} : Run g (.run m ρ) x → Run g (.run b (extend x ρ)) y →
      Run g (.run (.bind m b) ρ) y
  | recN {i j l n y} {ρ : Env} : ρ l = .num n →
      Run g (.iter (ρ i) (ρ j) n) y → Run g (.run (.recN i j l) ρ) y
  | beta {b ρ x y} : Run g (.run b (extend x ρ)) y → Run g (.invoke (.clos b ρ) x) y
  | read {i} : Run g (.invoke .oracle (.num i)) (.num (g i))
  | base {z h} : Run g (.iter z h 0) z
  | step {z h n x y} : Run g (.iter z h n) x → Run g (.advance h n x) y →
      Run g (.iter z h (n+1)) y
  | advance {h n a f y} : Run g (.invoke h (.num n)) f → Run g (.invoke f a) y →
      Run g (.advance h n a) y

theorem Run.unique {g j x} (d : Run g j x) : ∀ {y}, Run g j y → x = y := by
  induction d <;> intro y h <;> cases h <;> first | rfl | solve_by_elim | grind

def follow (g : Stream) : Dialogue → Data
  | .leaf x => x
  | .read i k => follow g (k (g i))

theorem reached (g t) : Has (follow g t) t := by
  induction t with
  | leaf => exact .here
  | read i k ih => exact .next (ih (g i))

theorem followJoin (g t k) : follow g (join t k) = follow g (k (follow g t)) := by
  induction t with
  | leaf => rfl
  | read i f ih => exact ih (g i)

theorem Eval.runOn {j t} (d : Eval j t) (g) : Run g j (follow g t) := by
  induction d with
  | ret => exact .ret
  | lam => exact .lam
  | zero => exact .zero
  | succ e => exact .succ e
  | call _ ih => exact .call ih
  | bind _ _ ih jh => rw [followJoin]; exact .bind ih (jh _ (reached g _))
  | recN e _ ih => exact .recN e ih
  | beta _ ih => exact .beta ih
  | read => exact .read
  | base => exact .base
  | step _ _ ih jh => rw [followJoin]; exact .step ih (jh _ (reached g _))
  | advance _ _ ih jh => rw [followJoin]; exact .advance ih (jh _ (reached g _))

theorem followTask (g q) : follow g (result q) = .num (Addressed.task q g) := by
  induction q with
  | answer => rfl
  | read i f ih => exact ih (g i)

theorem Source.runOn (w : Source) (g) :
    Run g (.run w.term initial) (.num (Addressed.task w.tree g)) := by
  rw [← followTask]
  exact w.evaluates.runOn g

theorem Source.exact (w : Source) (g m) :
    Run g (.run w.term initial) (.num m) ↔ m = Addressed.task w.tree g :=
  ⟨fun h => Data.num.inj (h.unique (w.runOn g)),fun e => e.symm ▸ w.runOn g⟩

end Aperture.Pure.Oracle
