import PRALogic.Derives
import LogicCommon.Hilbert

/-!
The existing natural-deduction PRA calculus supports the shared Hilbert proof
patterns at any fixed theory and hypothesis context. This adapter derives the
three Hilbert axiom schemas using the existing introduction, elimination,
hypothesis and classical rules. It changes no PRA constructor.
-/
namespace Aperture.PRA.Object

def hilbert (A : Theory) (Γ : List Fm) : LogicCommon.Hilbert Fm where
  derives := Derives A Γ
  imp := Fm.imp
  neg := Fm.neg
  mp := fun h k => Derives.impE h k
  k1 := fun p q => by
    apply Derives.impI
    apply Derives.impI
    exact Derives.hyp (by simp)
  k2 := fun p q r => by
    apply Derives.impI
    apply Derives.impI
    apply Derives.impI
    let Δ := p :: (.imp p q) :: (.imp p (.imp q r)) :: Γ
    have h : Derives A Δ (.imp p (.imp q r)) := Derives.hyp (by simp [Δ])
    have k : Derives A Δ (.imp p q) := Derives.hyp (by simp [Δ])
    have x : Derives A Δ p := Derives.hyp (by simp [Δ])
    exact Derives.impE (Derives.impE h x) (Derives.impE k x)
  k3 := fun p q => by
    apply Derives.impI
    apply Derives.impI
    apply Derives.classical
    let Δ := q.neg :: p :: (.imp q.neg p.neg) :: Γ
    have h : Derives A Δ (.imp q.neg p.neg) := Derives.hyp (by simp [Δ])
    have nq : Derives A Δ q.neg := Derives.hyp (by simp [Δ])
    have hp : Derives A Δ p := Derives.hyp (by simp [Δ])
    exact Derives.impE (Derives.impE h nq) hp

end Aperture.PRA.Object
