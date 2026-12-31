import L2Logic.PRGraphCompose

/-! Syntactic fusion commutes with the literal coding combinators. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.Context
open Aperture.Bridge Aperture.Code

theorem composeInputOne {m k : Nat} (f : PR 1) (a : PR k) (gs : Fin k→PR m) :
    composeInputs (one f a) gs=one f (composeInputs a gs) := rfl

theorem composeInputTwo {m k : Nat} (f : PR 2) (a b : PR k) (gs : Fin k→PR m) :
    composeInputs (two f a b) gs=two f (composeInputs a gs) (composeInputs b gs) := by
  simp only [two,composeInputs]
  congr 1
  funext i
  refine Fin.cases rfl (fun _=>rfl) i

theorem composeInputAdd {m k : Nat} (a b : PR k) (gs : Fin k→PR m) :
    composeInputs (add a b) gs=add (composeInputs a gs) (composeInputs b gs) :=
  composeInputTwo plus b a gs

theorem composeInputPair {m k : Nat} (a b : PR k) (gs : Fin k→PR m) :
    composeInputs (pair a b) gs=pair (composeInputs a gs) (composeInputs b gs) := by
  simp only [pair,composeInputAdd,composeInputOne]

#print axioms composeInputPair
end L2Logic.ACA0.Context
