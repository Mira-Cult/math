import LeanToStock
import LeanToPRA.RunPlusAcceptance
set_option autoImplicit false
namespace LeanToStock.Tests
open Aperture.PRA Aperture.PRA.Object
open Aperture.PRA.Object.Certificates.Compact

stock_from_pra Aperture.Code.runPlus
stock_from_pra Aperture.Code.runPlus

example : Aperture.Code.runPlus_stock.goal =
    stockGoal Aperture.Code.runPlus_nat_pra.formula := rfl

example : ∃ pf : Z3Source.Pf,
      Z3Source.infer [Aperture.Code.runPlus_stock.goal.arity,1] pf=
        some ⟨[],[Aperture.Code.runPlus_stock.goal.formula.raw]⟩ ∧
      ArithmeticCalculusL2.Scoped.Aca.ACA pf := actualChecker Aperture.Code.runPlus_stock

example : (∀ ν : Nat→Nat,Aperture.Code.runPlus_nat_pra.formula.holds ν) ↔
    Aperture.Code.runPlus_stock.goal.meaning := stockGoalMeaning _

theorem ordinary (x : Nat) : x=x := rfl
pra_compile_nat ordinary
stock_from_pra ordinary
example : ordinary_stock.goal.derives := ordinary_stock.proofExists

theorem model (M : Type) [Ops M] [Model M] (x : M) : S x=S x := rfl
pra_compile model
stock_from_pra model
example : model_stock.goal.derives := model_stock.proofExists

#print axioms Aperture.Code.runPlus_stock
#print axioms ordinary_stock
#print axioms model_stock
end LeanToStock.Tests
