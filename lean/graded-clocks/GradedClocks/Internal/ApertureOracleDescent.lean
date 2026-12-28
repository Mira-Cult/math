import GradedClocks.Internal.ApertureOnlineControl

/-! A genuine oracle witness for numerical descent. The accumulator is
the current candidate failed index. Repeated queries deliberately hit
the prefix cache after the online translation. -/
namespace Aperture.Pure.Oracle.Natural
open Descent
open Online.Control (less lessOK order)

-- Given n at slot zero, return n-1 using the index of the last iteration.
def pred : E := .bind .zero (.bind (.lam (.lam (.ret 1))) (.recN 1 0 2))

-- Slots zero and one hold y and x. Apply predecessor y times to x.
def minus : E := .bind (.lam (.lam pred)) (.recN 2 0 1)

-- Entry slots are candidate a, loop index, count, zero, oracle.
-- If g(a) - g(a+1) is positive return a+1, otherwise return a.
def body : E :=
  .bind (.succ 0)
    (.bind (.call 5 1)
      (.bind (.call 6 1)
        (.bind minus
          (.bind (.lam (.lam (.ret 5))) (.recN 5 0 1)))))

def search : E := .bind .zero (.bind (.call 1 0)
  (.bind (.lam (.lam body)) (.recN 2 0 1)))

abbrev nat := Syntax.Proper.ground
abbrev op := Syntax.Proper.arr nat nat
abbrev method := Syntax.Proper.arr nat op

def predTyped (Γ) : Check (nat::Γ) pred nat :=
  .bind .zero (.bind (a := method) (.lam (.lam (.ret rfl))) (.recN rfl rfl rfl))

def minusTyped (Γ) : Check (nat::nat::Γ) minus nat :=
  .bind (a := method) (.lam (.lam (predTyped _))) (.recN rfl rfl rfl)

def source : Source where
  term := search
  typed := .bind .zero (.bind (a := nat) (.call (a := nat) rfl rfl)
    (.bind (a := method) (.lam (.lam
      (.bind (.succ rfl) (.bind (a := nat) (.call (a := nat) rfl rfl)
        (.bind (a := nat) (.call (a := nat) rfl rfl)
          (.bind (minusTyped _) (.bind (a := method)
            (.lam (.lam (.ret rfl))) (.recN rfl rfl rfl))))))))
      (.recN rfl rfl rfl)))

variable (g : Stream)

theorem predRun (ρ : Env) (n : Nat) :
    Run g (.run pred (extend (.num n) ρ)) (.num (n-1)) := by
  apply Run.bind Run.zero
  apply Run.bind Run.lam
  refine .recN (n := n) rfl ?_
  change Run g (.iter (.num 0) (.clos (.lam (.ret 1)) (extend (.num 0) (extend (.num n) ρ))) n) _
  generalize extend (Data.num 0) (extend (.num n) ρ) = σ
  induction n with
  | zero => exact .base
  | succ n ih => exact .step ih (.advance (.beta .lam) (.beta .ret))

theorem minusRun (ρ : Env) (x y : Nat) :
    Run g (.run minus (extend (.num y) (extend (.num x) ρ))) (.num (x-y)) := by
  apply Run.bind Run.lam
  refine .recN (n := y) rfl ?_
  change Run g (.iter (.num x) (.clos (.lam pred) (extend (.num y) (extend (.num x) ρ))) y) _
  generalize extend (Data.num y) (extend (.num x) ρ) = σ
  induction y with
  | zero => exact .base
  | succ y ih =>
    rw [← Nat.sub_sub]
    exact .step ih (.advance (.beta .lam) (.beta (predRun g _ _)))

def next (a : Nat) := if g (a+1) < g a then a+1 else a
def candidate : Nat → Nat
  | 0 => 0
  | i+1 => next g (candidate i)

def locals (n : Nat) := extend (Data.num n) (extend (.num 0) initial)

theorem bodyRun (n i a : Nat) :
    Run g (.run body (extend (.num a) (extend (.num i) (locals n)))) (.num (next g a)) := by
  refine .bind (.succ (n := a) rfl) ?_
  apply Run.bind (Run.call (Run.read (i := a)))
  apply Run.bind (Run.call (Run.read (i := a+1)))
  apply Run.bind (minusRun g _ (g a) (g (a+1)))
  apply Run.bind Run.lam
  refine .recN (n := g a - g (a+1)) rfl ?_
  have loop (d : Nat) (σ : Env) (eq : σ 3 = .num (a+1)) :
      Run g (.iter (.num a) (.clos (.lam (.ret 5)) σ) d)
        (.num (if d = 0 then a else a+1)) := by
    induction d with
    | zero => exact .base
    | succ d ih =>
      simp only [Nat.succ_ne_zero,↓reduceIte]
      apply Run.step ih
      apply Run.advance (Run.beta Run.lam)
      apply Run.beta
      rw [← eq]
      exact .ret
  rw [show next g a = (if g a - g (a+1) = 0 then a else a+1) by unfold next; split <;> split <;> omega]
  exact loop _ _ rfl

theorem searchRun : Run g (.run search initial) (.num (candidate g (g 0))) := by
  apply Run.bind Run.zero
  apply Run.bind (Run.call (Run.read (i := 0)))
  apply Run.bind Run.lam
  refine .recN (n := g 0) rfl ?_
  suffices ∀ d, Run g (.iter (.num 0) (.clos (.lam body) (locals (g 0))) d)
      (.num (candidate g d)) from this _
  intro d
  induction d with
  | zero => exact .base
  | succ d ih => exact .step ih (.advance (.beta .lam) (.beta (bodyRun g _ _ _)))

theorem invariant (n : Nat) :
    let a := candidate g n
    (∀ i, i < a → g (i+1) < g i) ∧
    (g (a+1) < g a → g a + n ≤ g 0) := by
  induction n with
  | zero => exact ⟨fun i h => False.elim (Nat.not_lt_zero i h),fun _ => Nat.le_refl _⟩
  | succ n ih =>
    obtain ⟨early,cost⟩ := ih
    dsimp only [candidate,next]
    split
    · rename_i lt
      specialize cost lt
      constructor
      · intro i hi
        by_cases e : i = candidate g n
        · subst i; exact lt
        · exact early i (by omega)
      · intro; omega
    · rename_i ge
      exact ⟨early,fun lt => False.elim (ge lt)⟩

theorem firstFailure {m} (h : Run g (.run source.term initial) (.num m)) : First order g m := by
  have e := Data.num.inj (h.unique (searchRun g))
  subst m
  obtain ⟨early,cost⟩ := invariant g (g 0)
  refine ⟨early,?_⟩
  change ¬ g (candidate g (g 0)+1) < g (candidate g (g 0))
  intro lt
  specialize cost lt
  omega

theorem adequate {m} (h : Run g (.run source.term initial) (.num m)) :
    Bridge.test less (g (m+1)) (g m) ≠ 1 :=
  fun e => (firstFailure g h).2 ((lessOK _ _).mp e)

theorem exactReader : Cache.reader (Bridge.test less) source.tree [] = descent order := by
  apply firstTree
  intro f
  obtain ⟨m,early,fail,count⟩ := Cache.firstInvalid (Bridge.test less) f source.tree
    (adequate f (source.runOn f))
  exact ⟨m,⟨fun i hi => (lessOK _ _).mp (early i hi),
    fun h => fail ((lessOK _ _).mpr h)⟩,count⟩

def term := Online.seedTerm (Online.library less) (compile source.term)
def typing : Deriv [] (Pure.seed term) .ground :=
  typedSeed (Online.seedTyped (Online.library less) source.typed.translate.code)

theorem exactSeed (t : Tree Nat) : Sees (Pure.seed term) t ↔ t = descent order := by
  let p : Program source.tree := ⟨source.term,source.typed,source.evaluates⟩
  rw [← exactReader]
  exact Online.exactFork (Online.library less) p.online t

theorem clock (b : Bridge.Backend) :
    let ok := Width.fits (Factor.allSeals typing)
    Bridge.Clean (Raw.rules (Raw.annotate (Factor.program typing) ok)) Aperture.start ∧
    Raw.runTree (Factor.program typing) ok false = descent order ∧
    Tree.Below (descent order) (cap (32 * (Syntax.H typing.rows + 1)) false) :=
  b.transfer typing ((exactSeed _).mpr rfl)

end Aperture.Pure.Oracle.Natural
