import PRALogic.ModelAutomation.PackedArithmetic
import Lean

/-! Every fixed primitive-recursive program has the expected value on
standard numerals in every PRA model. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.Packed
open Aperture.Bridge Aperture.Code
open scoped Aperture.PRA.Packed
variable {M : Type} [Ops M] [Model M]

theorem evalStandard {m : Nat} (f : PR m) (xs : Fin m→Nat) :
    eval f (fun i=>lit (xs i)) = (lit (f.eval xs):M) := by
  induction f with
  | zero=>rw [Equations.zero];rfl
  | succ=>
    have h:(fun i:Fin 1=>(lit (xs i):M))=push (lit (xs 0)) Fin.elim0:=by
      funext i;exact Fin.cases rfl (fun j=>Fin.elim0 j) i
    rw [h];rfl
  | proj i=>rw [Equations.proj];rfl
  | comp f gs ih jh=>
    rw [Equations.comp]
    have e:(fun i=>eval (gs i) (fun j=>lit (xs j)))=(fun i=>(lit ((gs i).eval xs):M)):=funext fun i=>jh i xs
    rw [e];exact ih _
  | @recN n b s ib is =>
    let rest : Fin n→Nat:=fun i=>xs i.succ
    have xx:xs=cons (xs 0) rest:=by
      funext i;exact Fin.cases rfl (fun _=>rfl) i
    rw [xx]
    generalize xs 0 = q
    clear xx
    induction q with
    | zero =>
      have h:(fun i=>(lit (cons 0 rest i):M))=push Z (fun i=>lit (rest i)):=by
        funext i;exact Fin.cases rfl (fun _=>rfl) i
      rw [h,Equations.recZ]
      exact ib rest
    | succ q ih =>
      have h:(fun i=>(lit (cons (q+1) rest i):M))=push (S (lit q)) (fun i=>lit (rest i)):=by
        funext i;exact Fin.cases rfl (fun _=>rfl) i
      have h0:(fun i=>(lit (cons q rest i):M))=push (lit q) (fun i=>lit (rest i)):=by
        funext i;exact Fin.cases rfl (fun _=>rfl) i
      rw [h0] at ih
      rw [h,Equations.recS,ih]
      have eq : push (lit ((PR.recN b s).eval (cons q rest))) (push (lit q) (fun i=>lit (rest i)))=
        (fun i=>(lit (cons ((PR.recN b s).eval (cons q rest)) (cons q rest) i):M)):=by
        funext i;exact Fin.cases rfl (fun j=>Fin.cases rfl (fun _=>rfl) j) i
      rw [eq,is]
      rfl

#print axioms evalStandard
end Aperture.PRA.Packed
