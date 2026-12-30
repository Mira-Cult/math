import OriginalSeedRecoder.Transport.PortTests

/-! Parallel inversion on cells and allocated ports. No finiteness assumption on the model lists. -/
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss)
open BoolCode (both either)
variable {M : Type} [Ops M] [Model M]
variable {f e g a i xs ns : M}

theorem Ports.nil : Ports f e g Z Z := by
  refine ⟨rfl,?_⟩
  intro i h;rw [widthNil] at h;exact False.elim (noSuccZ _ h)

theorem Ports.cons (h : Var g i (port f e a)) (r : Ports f e g xs ns) :
    Ports f e g (consN a xs) (consN i ns) := by
  rw [Ports,widthCons,widthCons]
  refine ⟨congrArg S r.1,?_⟩
  intro j k
  rcases Checker.peel j with rfl | ⟨m,rfl⟩
  · rw [slotZ,slotZ];exact h
  · rw [slotS,slotS];exact r.2 _ (lePred k)

theorem Ports.nilInv (h : Ports f e g Z ns) : ns = Z := by
  rcases splitCons ns with rfl | ⟨j,s,rfl⟩
  · rfl
  · have t := h.1;rw [widthNil,widthCons] at t
    exact False.elim (Equations.nz _ t.symm)

theorem Ports.ne (h : Ports f e g (consN a xs) ns) : ns ≠ Z := by
  intro v
  have t := h.1;rw [widthCons,v,widthNil] at t
  exact Equations.nz _ t

theorem Ports.head (h : Ports f e g (consN a xs) ns) :
    Var g (Aperture.PRA.head ns) (port f e a) := by
  have t := h.2 Z (by rw [widthCons];exact leSucc (leZ _))
  rw [slotZ,← cons_decode h.ne,slotZ] at t
  exact t

theorem Ports.tail (h : Ports f e g (consN a xs) ns) :
    Ports f e g xs (Aperture.PRA.tail ns) := by
  have l := h.1
  rw [widthCons,← cons_decode h.ne,widthCons] at l
  refine ⟨Equations.inj _ _ l,?_⟩
  intro j k
  have r := h.2 (S j) (by rw [widthCons];exact leSucc k)
  rw [slotS,← cons_decode h.ne,slotS] at r
  exact r

theorem Ports.topL (h : Ports Z e g (consN a xs) ns) :
    Var g (Aperture.PRA.head ns) (View.interp e a) := by
  have t := h.head;rw [port,condZ] at t;exact t

theorem Ports.topR (h : Ports O e g (consN a xs) ns) :
    Var g (Aperture.PRA.head ns) (View.neg (View.interp e a)) := by
  have t := h.head;rw [port,show (O : M) = S Z from rfl,condS] at t;exact t

theorem Ports.extra (h : Ports f e g xs ns) (t : M) : Ports f e (consN t g) xs ns :=
  ⟨h.1,fun j k => (h.2 j k).extra _⟩

theorem Ports.contract (h : Ports f e g (consN a xs) ns) :
    Ports f e g (consN a (consN a xs)) (consN (Aperture.PRA.head ns) ns) :=
  .cons h.head h

#print axioms Ports.contract
end Aperture.PRA.Finite.Expr.Plain
