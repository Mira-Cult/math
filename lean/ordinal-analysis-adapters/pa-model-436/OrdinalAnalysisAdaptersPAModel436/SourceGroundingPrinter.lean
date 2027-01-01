import OrdinalAnalysisAdaptersPAModel436.SourceGroundingConnectives
set_option autoImplicit false
set_option warningAsError true
namespace PALogic.Spec.PA.NumericSyntax.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Aperture.PRA.Model M] {k:Nat}

def groundPR (a e:PR k):PR k:=.comp groundRangePR (Fin.cases (inc a) (Fin.cases a (fun _=>e)))
def groundExceptPR (a e x:PR k):PR k:=.comp groundExceptRangePR (Fin.cases (inc a) (Fin.cases a (fun _=>Aperture.Code.pair e x)))

theorem groundPrinter (a e:PR k)(v:Fin k→M): eval (groundPR a e) v=ground (eval a v) (eval e v):=by
  unfold groundPR ground groundRange at3
  rw [Equations.comp]
  congr 1
  funext j;refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun j=>Fin.cases ?_ (fun j=>j.elim0) j) j) j <;> simp only [Fin.cases_zero,Fin.cases_succ,incE] <;> rfl

theorem groundExceptPrinter (a e x:PR k)(v:Fin k→M): eval (groundExceptPR a e x) v=groundExcept (eval a v) (eval e v) (eval x v):=by
  unfold groundExceptPR groundExcept groundExceptRange at3
  rw [Equations.comp]
  congr 1
  funext j;refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun j=>Fin.cases ?_ (fun j=>j.elim0) j) j) j <;> simp only [Fin.cases_zero,Fin.cases_succ,incE,pairE] <;> rfl

#print axioms groundPrinter
#print axioms groundExceptPrinter
end PALogic.Spec.PA.NumericSyntax.Model
