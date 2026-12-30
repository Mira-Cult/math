import PRALogic.ModelArithmetic

/-! Numeral substructure of an arbitrary PRA model, for every *fixed* PR
description. No reflection or evaluation of arbitrary model-valued inputs. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockModelStandardPart
open Bridge Code
variable {M : Type} [Ops M] [Model M]

omit [Model M] in
theorem push_lit {k : Nat} (n : Nat) (a : Fin k → Nat) :
    (fun i => lit (Bridge.cons n a i) : Fin (k+1) → M) =
      push (lit n) (fun i => lit (a i)) := by
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

theorem eval_lit {k : Nat} (p : PR k) (a : Fin k → Nat) :
    eval p (fun i => lit (a i)) = (lit (p.eval a) : M) := by
  induction p with
  | zero => rw [Equations.zero]; rfl
  | succ =>
    have w : (fun i => lit (a i) : Fin 1 → M) = push (lit (a 0)) Fin.elim0 := by
      funext i
      exact Fin.cases rfl (fun j => Fin.elim0 j) i
    rw [w]
    rfl
  | proj i => rw [Equations.proj]; rfl
  | comp f g ihf ihg =>
    rw [Equations.comp]
    have h : (fun i => eval (g i) (fun j => lit (a j)) : _ → M) =
        (fun i => lit ((g i).eval a)) := funext fun i => ihg i a
    rw [h,ihf]
    rfl
  | recN b r ihb ihr =>
    let args : Fin _ → Nat := fun i => a i.succ
    have ap : a = Bridge.cons (a 0) args := by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    conv => lhs; arg 2; rw [ap]
    conv => rhs; arg 1; arg 2; rw [ap]
    let x := a 0
    change eval (.recN b r) (fun i => lit (Bridge.cons x args i)) =
      lit ((PR.recN b r).eval (Bridge.cons x args))
    clear ap
    induction x with
    | zero =>
      rw [push_lit]
      change eval (.recN b r) (push Z (fun i => lit (args i))) = _
      rw [Equations.recZ,ihb]
      rfl
    | succ n ih =>
      rw [push_lit]
      change eval (.recN b r) (push (S (lit n)) (fun i => lit (args i))) = _
      rw [Equations.recS,← (push_lit n args),ih]
      rw [← push_lit,ihr]
      rfl

theorem unary_lit (p : PR 1) (a : Nat) :
    at1 p (lit a : M) = lit (Aperture.Code.unary p a) := by
  unfold at1 Aperture.Code.unary
  have h : (fun i => lit (Bridge.cons a Fin.elim0 i) : Fin 1 → M) = push (lit a) Fin.elim0 := by
    rw [push_lit]
    congr 1
    funext i
    exact Fin.elim0 i
  rw [← h,eval_lit]

#print axioms eval_lit
#print axioms unary_lit
end Aperture.PRA.StockModelStandardPart
