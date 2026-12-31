import OrdinalAnalysisAdaptersGoodsteinMathlib436.LiteralOmegaGoodstein
import OrdinalAnalysisAdaptersGoodsteinMathlib436.LiteralGoodsteinDiagonalGraph

/-! Exact completion of the earlier source-diagonal theorem: the
previous explicit C-derivation premise is discharged by the original
omega-model sentence. The chosen literal native run formula denotes
precisely the same original Goodstein numerical zero test, and is
used throughout the source checker and actual diagonal graph. -/
set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.Goodstein.Coded
open L2Logic.CodedOmega L2Logic.CodedOmega.Literal L2Logic.CodedOmega.Literal.L2Transfer
open L2Logic.Arithmetized L2Logic.L2 L2Logic.ACA0.Context L2Logic.Indexed PALogic.Spec.PA PALogic.PAControls PALogic.PRRepresentation Aperture.Bridge Aperture.Code LogicCommon.Hilbert
open Nat.Partrec (Code)
open Nat.Partrec.Code Denumerable OrdinalProperties.CertifiedDiagonal

theorem nativeGoodsteinDiagonalGraph {R S:Real}(h:Compositional R S)(c:ModelArithmeticComprehension S)
    (T:L2Logic.L2.Form→Prop)(om:L2Logic.ACA0.Derives T omegaSentence):
    ∃ (d v:PR 3) (Dg:Nat→Nat),
        (∀ e x k,d.eval (v3 e x k)=flag e x k) ∧
        L2Logic.ACA0.Derives T (leastBoxOutputTotality nativeZeroFormula d (boxOutputProgram nativeZeroFormula d v)) ∧
        (∀ x y,(∃ w,test (leastAccept (boxAccept nativeZeroFormula d)) w x=1 ∧
          (boxOutputProgram nativeZeroFormula d v).eval (v2 x w)=y) ↔ y=Dg x) ∧
        (∀ U:Type,∀ M:U→Nat→Prop,∀ s:IndexEnv U,∀ a:Env,∀ x y,
          (∃ w,((leastOutputBody (boxAccept nativeZeroFormula d) (boxOutputProgram nativeZeroFormula d v)).compile
            (v3 (Term.num y) (Term.num w) (Term.num x))).holdsIndexed M a s)↔ y=Dg x) ∧
        Computable Dg ∧
        (∀ e,L2Logic.ACA0.Derives (extraPred nativeZeroFormula) (ofPA (programTotality d e)) →
          ∃ N,∀ x≥N,∀ y∈eval (ofNat Code e) x,y<Dg x) ∧
        ¬∃ e,L2Logic.ACA0.Derives (extraPred nativeZeroFormula) (ofPA (programTotality d e)) ∧
          ∀ x,Dg x∈eval (ofNat Code e) x := by
  let p:=nativeZeroFormula
  have cp:L2Logic.ACA0.Derives T (extraFormula p):=.mp omegaImpliesNativeGoodstein om
  obtain ⟨d,hd⟩:=literalFlag
  let C:=certifiedSource h c p d nativeZeroFormulaExact hd (sourceVerifier_prim p d)
  obtain ⟨v,ot,eq⟩:=actualTotalDiagonalGraph om p d nativeZeroFormulaClosed cp C (fun _ _=>rfl) hd
  refine ⟨d,v,OrdinalProperties.CertifiedDiagonal.diagonal C,hd,ot,eq,?_,actualSourceDiagonal h c p d nativeZeroFormulaExact hd (sourceVerifier_prim p d)⟩
  intro U M s a x y
  exact (show (∃ w,((leastOutputBody (boxAccept p d) (boxOutputProgram p d v)).compile
            (v3 (Term.num y) (Term.num w) (Term.num x))).holdsIndexed M a s)↔
        ∃ w,test (leastAccept (boxAccept p d)) w x=1 ∧
          (boxOutputProgram p d v).eval (v2 x w)=y from
    exists_congr fun w=>leastOutputFormulaMeaning M s a (boxAccept p d) (boxOutputProgram p d v) x w y).trans (eq x y)

#print axioms nativeGoodsteinDiagonalGraph
end OrdinalProperties.Goodstein.Coded
