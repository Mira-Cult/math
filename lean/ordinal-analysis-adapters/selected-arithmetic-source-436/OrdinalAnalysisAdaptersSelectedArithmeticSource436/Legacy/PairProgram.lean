import OrdinalAnalysisAdaptersSelectedArithmeticSource436.Legacy.SquarePair
import OrdinalAnalysisAdaptersSelectedArithmeticSource436.Legacy.RecFiber
import PRAL2BridgeMathlib436.LiteralTermInterpreterObject

/-! Exact arithmetic implementation of the polynomial pair in the
old least-set PR representation, not the internal Cantor codec. -/
set_option autoImplicit false
namespace OrdinalAnalysisAdaptersSelectedArithmeticSource436.Legacy
open L2Logic.L2 L2Logic.ACA0.Context
open L2Logic.CodedOmega.Literal L2Logic.CodedOmega.Literal.L2Transfer
open PALogic.Spec.PA (Term)
open PALogic.PRRepresentation Aperture.Bridge Aperture.Code LogicCommon.Hilbert
open OrdinalAnalysisAdaptersSelectedArithmeticSource436.Stream (p2)
variable {T:Form→Prop}{Γ:List Form}
def squareProgram : PR 2 :=
  let s:PR 2:=add (.proj 0) (.proj 1)
  add (two timesPR s s) (.proj 0)

theorem squareProgramGraph (i r:Term):
    D T Γ (graph squareProgram (p2 i r) (squarePair i r)):=by
  let s:PR 2:=add (.proj 0) (.proj 1)
  have l:D T Γ (graph (.proj 0:PR 2) (p2 i r) i):=eqRefl _
  have m:D T Γ (graph (.proj 1:PR 2) (p2 i r) r):=eqRefl _
  have g:D T Γ (graph s (p2 i r) (.add i r)):=graphAddInputs _ _ _ _ _ l m
  have sq:=graphMulInputs s s (p2 i r) (.add i r) (.add i r) g g
  exact graphAddInputs _ _ _ _ _ sq l

theorem squareProgramInjective (T:Form→Prop):PairInjective T squareProgram:=by
  intro Δ i r j u z g h
  have a:=compileFunctional squareProgram Δ (p2 i r) (squarePair i r) z (squareProgramGraph i r) g
  have b:=compileFunctional squareProgram Δ (p2 j u) (squarePair j u) z (squareProgramGraph j u) h
  exact squarePairInjective (eqTrans a (eqSymm b))

#print axioms squareProgramGraph
#print axioms squareProgramInjective
end OrdinalAnalysisAdaptersSelectedArithmeticSource436.Legacy
