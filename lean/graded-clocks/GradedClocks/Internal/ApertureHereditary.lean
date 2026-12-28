import GradedClocks.Internal.ApertureTransport

namespace Aperture.Factor
open Aperture.Pure
open Aperture.Pure.Oracle (Weak Tail Place placed)
open Syntax (Proper Argument mark)

def kappa (a : Proper) (o : Nat) (u : Proper) :=
  adapter (mark false (some 0) a) (mark true (some o) u)

theorem hereditary {a p o α β γ δ μ} (hp : Tail p α γ) (ho : Tail o β δ)
    (h : Place o (fun Y => sem (extend Y α) β a) μ δ) (u) (ρ) :
    Both ρ (kappa a o u) (sem γ μ u) (sem γ δ (Syntax.instantiate a p o u)) := by
  induction u generalizing γ δ μ p o with
  | ground | var => exact unchanged _ _
  | app f v ih =>
    have g := ih hp ho h
    by_cases e : o = f
    · subst f
      rw [sem,h o,ite_eq_left rfl,Syntax.instantiate]
      simp only [ite_true,semGraft,semWeak (hp.param _) ho.weak,kappa,mark,
        Bool.true_and,beq_self_eq_true]
      have m := active (α := α) (β := β) a (mark true (some o) v) g
      exact ⟨m.1,m.2⟩
    · rw [sem,h f,ite_eq_right e,Syntax.instantiate]
      simp only [ite_eq_right e,kappa,mark,Bool.true_and,Option.some_beq_some,
        beq_eq_false_iff_ne.mpr e]
      exact ⟨neutralOK g.1 g.2,neutralOK g.2 g.1⟩
  | arr u v i j =>
    have l := i hp ho h
    have r := j hp ho h
    exact ⟨arrOK l.2 r.1,arrOK l.1 r.2⟩
  | all b u ih =>
    cases b with
    | false =>
      have g := fun Y => ih (hp.lift Y) ho h
      exact ⟨allOK false (fun Y => (g Y).1),allOK false (fun Y => (g Y).2)⟩
    | true =>
      have g := fun F => ih hp (ho.lift F) (h.lift F)
      exact ⟨allOK true (fun F => (g F).1),allOK true (fun F => (g F).2)⟩

theorem instanceOK {α β u m ρ p} (x : Argument)
    (h : sem α β (.all x.operator u) m (run ρ p)) :
    sem α β (Syntax.normalize x u) m
      (run ρ (specialize (Syntax.specializeAt u x).row p)) := by
  cases x with
  | proper a =>
    change sem α β (Syntax.insert a 0 0 u) m (run ρ p)
    rw [semGraft]
    exact h _
  | lambda a =>
    have g := hereditary (a := a) (p := 0) (o := 0) (α := α) (β := β)
      (γ := α) (δ := β) (fun _ => rfl) (fun _ => rfl) (placed _ _) u ρ
    exact g.1 _ _ (h _)
  | bare f =>
    have g := hereditary (a := .app f (.var 0)) (p := 0) (o := 0) (α := α) (β := β)
      (γ := α) (δ := β) (fun _ => rfl) (fun _ => rfl) (placed _ _) u ρ
    exact g.1 _ _ (h _)

end Aperture.Factor
