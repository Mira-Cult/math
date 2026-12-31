import OrdinalAnalysisAdaptersGoodsteinMathlib436.LiteralBoxGraph
import OrdinalAnalysisAdaptersGoodsteinMathlib436.LiteralClosedGoodstein
import OrdinalAnalysisAdaptersGoodsteinMathlib436.LiteralLeastOutputMeaning

/-! The fixed Goodstein arithmetic sentence, actual certified source
program diagonal, and its literal total receipt/readout graph.
The remaining extra-sentence hypothesis is explicitly a source
derivation; it is not replaced by standard-model truth. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
namespace OrdinalProperties.Goodstein.Coded
open L2Logic.CodedOmega L2Logic.CodedOmega.Literal L2Logic.CodedOmega.Literal.L2Transfer
open L2Logic.Arithmetized L2Logic.L2 L2Logic.ACA0.Context L2Logic.Indexed PALogic.Spec.PA PALogic.PAControls PALogic.PRRepresentation Aperture.Bridge Aperture.Code LogicCommon.Hilbert
open Nat.Partrec (Code)
open Nat.Partrec.Code Denumerable OrdinalProperties.CertifiedDiagonal

theorem goodsteinDiagonalGraph {R S:Real} (h:Compositional R S) (c:ModelArithmeticComprehension S) :
    ∃ p:PALogic.Spec.PA.Form, (extraFormula p).freeNumVars=[] ∧
      (∀ a:PALogic.Spec.PA.Env,p.holds a↔run (a 0) (a 1)=0) ∧
      ∀ (T:L2Logic.L2.Form→Prop), L2Logic.ACA0.Derives T omegaSentence→
        L2Logic.ACA0.Derives T (extraFormula p)→
      ∃ (d v:PR 3) (Dg:Nat→Nat),
        (∀ e x k,d.eval (v3 e x k)=flag e x k) ∧
        L2Logic.ACA0.Derives T (leastBoxOutputTotality p d (boxOutputProgram p d v)) ∧
        (∀ x y,(∃ w,test (leastAccept (boxAccept p d)) w x=1 ∧
          (boxOutputProgram p d v).eval (v2 x w)=y) ↔ y=Dg x) ∧
        (∀ U:Type,∀ M:U→Nat→Prop,∀ s:IndexEnv U,∀ a:Env,∀ x y,
          (∃ w,((leastOutputBody (boxAccept p d) (boxOutputProgram p d v)).compile
            (v3 (Term.num y) (Term.num w) (Term.num x))).holdsIndexed M a s)↔ y=Dg x) ∧
        Computable Dg ∧
        (∀ e,L2Logic.ACA0.Derives (extraPred p) (ofPA (programTotality d e)) →
          ∃ N,∀ x≥N,∀ y∈eval (ofNat Code e) x,y<Dg x) ∧
        ¬∃ e,L2Logic.ACA0.Derives (extraPred p) (ofPA (programTotality d e)) ∧
          ∀ x,Dg x∈eval (ofNat Code e) x := by
  obtain ⟨p,closed,hp⟩:=closedZeroTestFormula
  refine ⟨p,closed,hp,?_⟩
  intro T om cp
  obtain ⟨d,hd⟩:=literalFlag
  let C:=certifiedSource h c p d hp hd (sourceVerifier_prim p d)
  obtain ⟨v,ot,eq⟩:=actualTotalDiagonalGraph om p d closed cp C (fun _ _=>rfl) hd
  refine ⟨d,v,OrdinalProperties.CertifiedDiagonal.diagonal C,hd,ot,eq,?_,actualSourceDiagonal h c p d hp hd (sourceVerifier_prim p d)⟩
  intro U M s a x y
  exact (show (∃ w,((leastOutputBody (boxAccept p d) (boxOutputProgram p d v)).compile
            (v3 (Term.num y) (Term.num w) (Term.num x))).holdsIndexed M a s)↔
        ∃ w,test (leastAccept (boxAccept p d)) w x=1 ∧ (boxOutputProgram p d v).eval (v2 x w)=y from
    exists_congr fun w=>leastOutputFormulaMeaning M s a (boxAccept p d) (boxOutputProgram p d v) x w y).trans (eq x y)

#print axioms goodsteinDiagonalGraph
end OrdinalProperties.Goodstein.Coded
