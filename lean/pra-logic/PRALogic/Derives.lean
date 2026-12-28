import PRALogic.Syntax

/-! Actual classical quantifier-free PRA deduction with assumptions and induction. -/
namespace Aperture.PRA.Object
open Bridge


abbrev Theory := Fm → Prop
def plain : Theory := fun _ => False
def cut (Γ : List Fm) (p : Fm) := max (scope Γ) p.bound

inductive Derives (A : Theory) : List Fm → Fm → Prop where
  | hyp {Γ p} (h : p ∈ Γ) : Derives A Γ p
  | weaken {Γ Δ p} (sub : ∀ q, q ∈ Γ → q ∈ Δ) (d : Derives A Γ p) : Derives A Δ p
  | inst {Γ p} (a : A p) (σ : Nat → Tm) : Derives A Γ (p.sub σ)
  | refl {Γ} (t : Tm) : Derives A Γ (.eq t t)
  | symm {Γ t u} (e : Derives A Γ (.eq t u)) : Derives A Γ (.eq u t)
  | trans {Γ t u v} (e : Derives A Γ (.eq t u)) (f : Derives A Γ (.eq u v)) :
      Derives A Γ (.eq t v)
  | cong {Γ k} (f : PR k) {v w : Fin k → Tm} (d : ∀ i, Derives A Γ (.eq (v i) (w i))) :
      Derives A Γ (.eq (.op f v) (.op f w))
  | nz {Γ} (t : Tm) : Derives A Γ (Fm.eq t.succ .zero).neg
  | inj {Γ t u} (e : Derives A Γ (.eq t.succ u.succ)) : Derives A Γ (.eq t u)
  | zero {Γ k} (v : Fin k → Tm) : Derives A Γ (.eq (.op .zero v) .zero)
  | proj {Γ k} (i : Fin k) (v : Fin k → Tm) :
      Derives A Γ (.eq (.op (.proj i) v) (v i))
  | comp {Γ k m} (f : PR m) (g : Fin m → PR k) (v : Fin k → Tm) :
      Derives A Γ (.eq (.op (.comp f g) v) (.op f (fun i => .op (g i) v)))
  | recZ {Γ k} (b : PR k) (r : PR (k+2)) (v : Fin k → Tm) :
      Derives A Γ (.eq (.op (.recN b r) (push .zero v)) (.op b v))
  | recS {Γ k} (b : PR k) (r : PR (k+2)) (t : Tm) (v : Fin k → Tm) :
      Derives A Γ (.eq (.op (.recN b r) (push t.succ v))
        (.op r (push (.op (.recN b r) (push t v)) (push t v))))
  | falseE {Γ p} (d : Derives A Γ .bot) : Derives A Γ p
  | impI {Γ p q} (d : Derives A (p::Γ) q) : Derives A Γ (.imp p q)
  | impE {Γ p q} (d : Derives A Γ (.imp p q)) (e : Derives A Γ p) : Derives A Γ q
  | classical {Γ p} (d : Derives A (p.neg::Γ) .bot) : Derives A Γ p
  | induction {Γ} (p : Fm) (t : Tm) (k : Nat) (fresh : cut Γ p ≤ k)
      (base : Derives A Γ (p.plug .zero))
      (step : Derives A (p.plug (.var k)::Γ) (p.plug (.succ (.var k)))) :
      Derives A Γ (p.plug t)


end Aperture.PRA.Object
