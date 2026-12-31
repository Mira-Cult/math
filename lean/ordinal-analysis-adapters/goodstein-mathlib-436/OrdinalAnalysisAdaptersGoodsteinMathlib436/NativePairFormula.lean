import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativePairPolynomial
import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativePRGraphFiber
import PRAL2BridgeMathlib436.LiteralMultiplicationGraph

set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.Object
open Aperture Bridge Code PRA.Packed PRA.Packed.Rows
open scoped Aperture.PRA.Packed
open L2Logic.CodedOmega.Literal
open L2Logic.CodedOmega.Literal.L2Transfer.ArithLaws

def sumTm (a b:Tm):Tm:=Tm.two plus b a
def productTm (a b:Tm):Tm:=Tm.two timesPR a b
def pairLhs:Tm:=sumTm (.var 2) (.var 2)
def pairRhs:Tm:=
  let a:=sumTm (.var 0) (.var 1)
  sumTm (productTm a (.succ a)) (sumTm (.var 1) (.var 1))
def pairEquation:Fm:=.eq (Tm.two pairProgram (.var 0) (.var 1)) (.var 2)
def pairPolynomialEquation:Fm:=.eq pairLhs pairRhs

theorem pairPolynomialForward : Derives plain [] (.imp pairEquation pairPolynomialEquation):=by
  apply complete
  intro M _ _ _ ν _
  simp only [pairEquation,pairPolynomialEquation,pairLhs,pairRhs,Fm.holds,sumTm,productTm,Tm.valTwo,Tm.valSucc,Tm.val]
  have e:at2 pairProgram (ν 0) (ν 1)=pairN (ν 0) (ν 1):=by unfold at2 pairProgram;rw [pairE,Equations.proj,Equations.proj];rfl
  rw [e]
  exact (pairPolynomial _ _ _).mp

theorem pairPolynomialReverse : Derives plain [] (.imp pairPolynomialEquation pairEquation):=by
  apply complete
  intro M _ _ _ ν _
  simp only [pairEquation,pairPolynomialEquation,pairLhs,pairRhs,Fm.holds,sumTm,productTm,Tm.valTwo,Tm.valSucc,Tm.val]
  have e:at2 pairProgram (ν 0) (ν 1)=pairN (ν 0) (ν 1):=by unfold at2 pairProgram;rw [pairE,Equations.proj,Equations.proj];rfl
  rw [e]
  exact (pairPolynomial _ _ _).mpr

end Aperture.PRA.Object

namespace L2Logic.ACA0.Context
open L2Logic.L2 L2Logic.CodedOmega PALogic.Spec.PA PALogic.PRRepresentation
open Aperture.Bridge Aperture.Code
open Aperture.PRA.Object (Tm Fm sumTm productTm pairLhs pairRhs pairEquation pairPolynomialEquation pairProgram pairPolynomialForward pairPolynomialReverse)
open L2Logic.CodedOmega.Literal L2Logic.CodedOmega.Literal.L2Transfer
open OrdinalProperties.Goodstein.Coded (v2 twoEqRead)
variable {T:L2Logic.L2.Form→Prop}{Γ:List L2Logic.L2.Form}

theorem sumTermGraph (ρ:Nat→Term)(a b:Tm)(x y:Term)
    (u:D T Γ (termGraph a ρ x))(v:D T Γ (termGraph b ρ y)):
    D T Γ (termGraph (sumTm a b) ρ (.add x y)):=by
  apply termOpIntro plus _ ρ (v2 y x) (.add x y) ?_ (weaken (graphPlus x y) (by simp))
  intro i
  exact Fin.cases v (fun j=>Fin.cases u (fun k=>Fin.elim0 k) j) i

theorem productTermGraph (ρ:Nat→Term)(a b:Tm)(x y:Term)
    (u:D T Γ (termGraph a ρ x))(v:D T Γ (termGraph b ρ y)):
    D T Γ (termGraph (productTm a b) ρ (.mul x y)):=by
  apply termOpIntro timesPR _ ρ (v2 x y) (.mul x y) ?_ (timesGraph x y)
  intro i
  exact Fin.cases u (fun j=>Fin.cases v (fun k=>Fin.elim0 k) j) i

theorem pairFormulaGraph (ρ:Nat→Term):
    D T Γ (pairFormula (ρ 0) (ρ 1) (ρ 2)) ↔ D T Γ (graph pairProgram (v2 (ρ 0) (ρ 1)) (ρ 2)):=by
  have v(i:Nat):D T Γ (termGraph (.var i) ρ (ρ i)):=(termVar i ρ _ Γ).mpr (eqRefl _)
  have lhs:D T Γ (termGraph pairLhs ρ (.add (ρ 2) (ρ 2))):=sumTermGraph ρ _ _ _ _ (v 2) (v 2)
  let a:=sumTm (.var 0) (.var 1)
  let A:=Term.add (ρ 0) (ρ 1)
  have sg:D T Γ (termGraph a ρ A):=sumTermGraph ρ _ _ _ _ (v 0) (v 1)
  have pg:D T Γ (termGraph (productTm a (.succ a)) ρ (.mul A (.succ A))):=
    productTermGraph ρ _ _ _ _ sg (termSuccGraph ρ a A sg)
  have rhs:D T Γ (termGraph pairRhs ρ (.add (.mul A (.succ A)) (.add (ρ 1) (ρ 1)))):=
    sumTermGraph ρ _ _ _ _ pg (sumTermGraph ρ _ _ _ _ (v 1) (v 1))
  have pairRead:=twoEqRead (T:=T) (Γ:=Γ) pairProgram (.var 0) (.var 1) (.var 2) ρ _ _ _ (v 0) (v 1) (v 2)
  have forward:D T [] (.imp (translate ρ pairEquation) (translate ρ pairPolynomialEquation)):=
    praLiteralTransfer (T:=T) pairPolynomialForward ρ
  have reverse:D T [] (.imp (translate ρ pairPolynomialEquation) (translate ρ pairEquation)):=
    praLiteralTransfer (T:=T) pairPolynomialReverse ρ
  constructor
  · intro d
    have poly:D T Γ (translate ρ pairPolynomialEquation):=eqIntro pairLhs pairRhs ρ _ _ lhs rhs d
    exact pairRead.mp (mp (weaken reverse (by simp)) poly)
  · intro d
    have poly:=mp (weaken forward (by simp)) (pairRead.mpr d)
    exact eqElim pairLhs pairRhs ρ _ _ poly lhs rhs

#print axioms pairFormulaGraph
end L2Logic.ACA0.Context
