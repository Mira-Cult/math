import GradedClocks.Internal.ApertureFactorRel

namespace Aperture.Factor
open Aperture.Pure
open Aperture.Pure.Oracle (Weak Tail Place placed)
open Syntax (Proper Argument mark)

abbrev Types := Nat → Rel
abbrev Ops := Nat → Rel → Rel

def sem (α : Types) (β : Ops) : Proper → Rel
  | .ground => rigid
  | .var i => α i
  | .app f v => family (β f) (sem α β v)
  | .arr a b => arr (sem α β a) (sem α β b)
  | .all false b => allR (fun P => sem (extend P α) β b)
  | .all true b => allR (fun F => sem α (extend F β) b)

theorem semWeak {α β γ δ c d p o} (hp : Weak c p α γ) (ho : Weak d o β δ) (u) :
    sem γ δ (Syntax.weaken p o c d u) = sem α β u := by
  induction u generalizing α β γ δ c d with
  | ground => rfl
  | var i => exact hp i
  | app f v ih => rw [Syntax.weaken,sem,ho f,ih hp ho,sem]
  | arr a b i j => rw [Syntax.weaken,sem,sem,i hp ho,j hp ho]
  | all b u ih =>
    cases b <;> rw [Syntax.weaken,sem,sem] <;> apply congrArg allR <;> funext v
    · rw [ih (hp.lift v) ho]
    · rw [ih hp (ho.lift v)]

theorem semInsert {x p o α β γ δ μ} (hp : Tail p α γ) (ho : Tail o β δ)
    (h : Place p (sem α β x) μ γ) (u) :
    sem γ δ (Syntax.insert x p o u) = sem μ δ u := by
  induction u generalizing γ δ μ p o with
  | ground => rfl
  | var i =>
    rw [Syntax.insert,sem,h i]
    split
    · exact semWeak hp.weak ho.weak _
    · rfl
  | app f v ih => rw [Syntax.insert,sem,sem,ih hp ho h]
  | arr a b i j => rw [Syntax.insert,sem,sem,i hp ho h,j hp ho h]
  | all b u ih =>
    cases b <;> rw [Syntax.insert,sem,sem] <;> apply congrArg allR <;> funext v
    · rw [ih (hp.lift v) ho (h.lift v)]
    · rw [ih hp (ho.lift v) h]

theorem semGraft (α β x u) :
    sem α β (Syntax.insert x 0 0 u) = sem (extend (sem α β x) α) β u :=
  semInsert (fun _ => rfl) (fun _ => rfl) (placed _ _) u

def Both (ρ : Pure.Env) (d : Maps) (A B : Rel) :=
  Hom A B (run ρ (d false)) ∧ Hom B A (run ρ (d true))

variable {ρ : Pure.Env} {d : Maps} {A B : Rel}

theorem unchanged (ρ A) : Both ρ (fun _ => ident) A A := ⟨identOK _ _,identOK _ _⟩

theorem move {α γ : Types} {i : Nat} (h : Both ρ d (α i) (γ i))
    (same : ∀ j, i ≠ j → α j = γ j) (β : Ops) (u : Proper) :
    Both ρ (transport d (mark false (some i) u)) (sem α β u) (sem γ β u) := by
  induction u generalizing α γ β i with
  | ground => exact unchanged _ _
  | var j =>
    by_cases e : i = j
    · subst j
      simp only [mark,Bool.not_false,Bool.true_and,beq_self_eq_true,transport,ite_true,sem]
      exact h
    · rw [sem,sem,same j e]
      simp only [mark,Bool.not_false,Bool.true_and,Option.some_beq_some,
        beq_eq_false_iff_ne.mpr e,transport,Bool.false_eq_true,ite_false]
      exact unchanged _ _
  | arr a b ih jh =>
    have l := ih h same β
    have r := jh h same β
    exact ⟨arrOK l.2 r.1,arrOK l.1 r.2⟩
  | app f a ih =>
    have l := ih h same β
    exact ⟨neutralOK l.1 l.2,neutralOK l.2 l.1⟩
  | all b u ih =>
    cases b with
    | false =>
      have g (Y : Rel) := ih (α := extend Y α) (γ := extend Y γ) (i := i+1) h
        (by intro j; cases j with
            | zero => exact fun _ => rfl
            | succ j => exact fun e => same j (by omega)) β
      exact ⟨allOK false (fun Y => (g Y).1), allOK false (fun Y => (g Y).2)⟩
    | true =>
      have g := fun F => ih h same (extend F β)
      exact ⟨allOK true (fun F => (g F).1), allOK true (fun F => (g F).2)⟩

theorem active {α β} (a : Proper) (u : Width.Ty) (h : Both ρ d A B) :
    Both ρ (fun b => if b then reverse (mark false (some 0) a) d
        else forward (mark false (some 0) a) u d)
      (family (fun Y => sem (extend Y α) β a) A) (sem (extend B α) β a) := by
  let F := fun Y => sem (extend Y α) β a
  constructor
  · intro x y e
    apply (F B).right (beta _ _ _)
    change F B x (.app (.app y (run (extend y ρ) (.skip (d false))))
      (run (extend y ρ) (.skip (d true))))
    rw [runSkip,runSkip]
    exact e B _ _ h.1 h.2
  · intro x y e
    apply (family F A).right (beta _ _ _)
    intro Y l r hl hr
    apply (F Y).right (.left (beta _ _ _))
    apply (F Y).right (beta _ _ _)
    let σ := extend r (extend l (extend y ρ))
    have c : Both σ (changeMaps d) B Y := by
      constructor
      · apply compOK (B := A) hl
        rw [run3]; exact h.2
      · apply compOK (B := A) _ hr
        rw [run3]; exact h.1
    have m := move (α := extend B α) (γ := extend Y α) (i := 0) c
      (by intro j; cases j <;> simp [extend]) β a
    exact m.1 x y e

end Aperture.Factor
