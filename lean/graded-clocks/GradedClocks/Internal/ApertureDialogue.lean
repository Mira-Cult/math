import GradedClocks.Internal.ApertureOracle

namespace Aperture.Pure.Oracle
open Online
abbrev Handler := Nat → Online.Action
abbrev Post := Data → List Nat → Obs

def fold (op : Handler) : Dialogue → List Nat → Post → Obs
  | .leaf x, p, u => u x p
  | .read i k, p, u => op i p (fun j q => fold op (k j) q u)

theorem foldJoin (op : Handler) (t : Dialogue) (k : Data → Dialogue) (p u) :
    fold op (join t k) p u = fold op t p (fun x q => fold op (k x) q u) := by
  induction t generalizing p with
  | leaf => rfl
  | read i f ih => simp only [fold,join,ih]

inductive Rel (st : Online.State) (op : Handler) : Data → Value → Prop where
  | free {i} : Rel st op (.free i) (.free i)
  | num {n v} : Num n v → Rel st op (.num n) v
  | oracle {r} : Service st op r → Rel st op .oracle r
  | clos {b} {ρ : Env} {σ : Locals} : (∀ i, Rel st op (ρ i) (σ i)) →
      Rel st op (.clos b ρ) (.clos (compile b) σ)

def Cont (st : Online.State) (op : Handler) (t : Dialogue) (u : Post) (k : Value) :=
  ∀ x, Has x t → ∀ v, Rel st op x v →
    Calls k v (fun g => ∀ q τ, st q τ → Runs (.call g τ .done) (u x q))

def Impl (st : Online.State) (op : Handler) (t : Dialogue) (f : Value) :=
  ∀ p σ, st p σ → Calls f σ (fun g => ∀ k u, Cont st op t u k →
    Runs (.call g k .done) (fold op t p u))

variable {st : Online.State} {op : Handler} {x : Data} {v : Value} {t : Dialogue} {ρ : Locals}

theorem pureOK (h : Rel st op x v) : Calls (.clos (.lam (.lam
    (.app (.app (.var 0) (.var 2)) (.var 1)))) ρ) v (Impl st op (.leaf x)) := by
  intro k r post
  apply Runs.beta
  apply Runs.lam
  apply post
  intro p σ hp l s cont
  apply Runs.beta
  apply Runs.lam
  apply cont
  intro a u ha
  apply Runs.beta
  apply Runs.app
  apply Runs.app
  apply Runs.var
  apply Runs.arg
  apply Runs.var
  apply Runs.fn
  apply ha x .here v h
  intro g hg
  exact .arg (.var (.fn (hg p σ hp)))

theorem returning {m} (d : Yields m ρ (Rel st op x)) :
    Yields (.app pureK m) ρ (Impl st op (.leaf x)) := by
  intro k r post
  apply Runs.app
  apply Runs.lam
  apply Runs.arg
  apply d
  intro y hy
  exact .fn (pureOK hy k r post)

def After (st : Online.State) (op : Handler) (t : Dialogue) (k : Data → Dialogue) (g : Value) :=
  ∀ a, Has a t → ∀ w, Rel st op a w → Calls g w (Impl st op (k a))

theorem seqOK {m b k} (d : Yields m ρ (Impl st op t)) (e : Yields b ρ (After st op t k)) :
    Yields (seq m b) ρ (Impl st op (join t k)) := by
  intro l r post
  apply Runs.app
  apply Runs.app
  apply Runs.lam
  apply Runs.arg
  apply d
  intro f hf
  apply Runs.fn
  apply Runs.beta
  apply Runs.lam
  apply Runs.arg
  apply e
  intro g hg
  apply Runs.fn
  apply Runs.beta
  apply Runs.lam
  apply post
  intro p σ hp l' r' cont
  apply Runs.beta
  apply Runs.lam
  apply cont
  intro a u ha
  rw [foldJoin]
  apply Runs.beta
  apply Runs.app
  apply Runs.app
  apply Runs.var
  apply Runs.arg
  apply Runs.var
  apply Runs.fn
  apply hf p σ hp
  intro h hh
  apply Runs.arg
  apply Runs.lam
  apply Runs.fn
  apply hh _ (fun y q => fold op (k y) q u)
  intro y hy w hw l'' r'' finish
  apply Runs.beta
  apply Runs.lam
  apply finish
  intro q τ hτ
  apply Runs.beta
  apply Runs.app
  apply Runs.app
  apply Runs.app
  apply Runs.var
  apply Runs.arg
  apply Runs.var
  apply Runs.fn
  apply hg y hy w hw
  intro m' hm'
  apply Runs.arg
  apply Runs.var
  apply Runs.fn
  apply hm' q τ hτ
  intro n hn
  exact .arg (.var (.fn (hn a u (fun z hz => ha z (hasJoin hy hz)))))

end Aperture.Pure.Oracle
