import PRAL2BridgeMathlib436.LiteralCompilerTemplate
import OrdinalAnalysisAdaptersGoodsteinMathlib436.LiteralSourceVerifier

/-! Exact numeral substitution readback of the original dynamic totality-code compiler. -/
set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.Goodstein.Coded
open L2Logic.CodedOmega L2Logic.CodedOmega.Literal PALogic.Spec.PA PALogic.PRRepresentation Aperture.Bridge Aperture.PRA
open ModelArithmetic

def totalityTemplate (d : PR 3) : Form :=
  .all 0 (.ex 1 (compile d (v3 (.var 2) (.var 0) (.var 1)) (.num 1)))

theorem totalityPrinterTemplate (d : PR 3) :
    FormulaTemplate (totalityCodeFamily d) (totalityTemplate d) := by
  let ts : Fin 3→TermTemplate:=Fin.cases .number
    (Fin.cases (.const (.var 0) (by decide)) (Fin.cases (.const (.var 1) (by decide)) Fin.elim0))
  let out:=TermTemplate.const (.num 1) (by decide)
  have fa:(fun i=>(ts i).family)=Fin.cases TermCodeFamily.number (Fin.cases (.const (.var 0)) (Fin.cases (.const (.var 1)) Fin.elim0)):=by
    funext i;exact Fin.cases rfl (fun j=>Fin.cases rfl (fun k=>Fin.cases rfl (fun z=>Fin.elim0 z) k) j) i
  have ta:(fun i=>(ts i).template)=v3 (.var 2) (.var 0) (.var 1):=by
    funext i;exact Fin.cases rfl (fun j=>Fin.cases rfl (fun k=>Fin.cases rfl (fun z=>Fin.elim0 z) k) j) i
  have h:=compileTemplateRead d ts out
  have h' : FormulaTemplate (compileFamily d (Fin.cases TermCodeFamily.number (Fin.cases (.const (.var 0)) (Fin.cases (.const (.var 1)) Fin.elim0))) (.const (.num 1)))
    (compile d (v3 (.var 2) (.var 0) (.var 1)) (.num 1)) := by
    intro M _ _ z
    have q:=h M z
    have pg:=congrArg (fun v=>at1 (compileFamily d v out.family).program z) fa
    have tg:=congrArg (fun v=>subFormM true (lit 2) (numeralM z)
      (lit (formCode (L2Logic.L2.ofPA (compile d v out.template))))) ta
    exact pg.symm.trans (q.trans tg)
  exact templateAll 0 (by decide) (templateEx 1 (by decide) h')

#print axioms totalityPrinterTemplate
end OrdinalProperties.Goodstein.Coded
