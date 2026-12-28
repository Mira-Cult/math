import GuardedSequent.SourceAdmission
import ArithmeticCalculus

/-! Actual source constructors, including a real source cut around
comprehension and a real source induction rule, through the original
guarded compiler and its actual cut-free target normalizer. -/
namespace GuardedSequent.Tests.SourceAdmission
open ArithmeticCalculus GuardedSequent.Source

def phi : Fm := .eqN (.var 0) .zero
def compGoal := compFormula .nat phi
def compCut : Pf := .cut compGoal (.wkR compGoal (.comp .nat phi)) (.id compGoal)
def compClosed : ClosedDerivation 2 compGoal := ⟨compCut, by decide⟩

def indPhi : Fm := .eqN (.var 0) (.var 0)
def indGoal := indFormula indPhi
def indClosed : ClosedDerivation 2 indGoal := ⟨.ind indPhi, by decide⟩

def classPhi : Fm := .all .cls (.imp (.memR 0 0) (.memR 0 0))
def classGoal := compFormula .real classPhi
def classClosed : ClosedDerivation 3 classGoal := ⟨.comp .real classPhi, by decide⟩

def compCompiled := compile (by decide : 1 < (Ctx.empty 2).length) compClosed.admission
def compNormalized := normalize (by decide : 1 < (Ctx.empty 2).length) compClosed.admission
def indNormalized := normalize (by decide : 1 < (Ctx.empty 2).length) indClosed.admission
def classNormalized := normalize (by decide : 1 < (Ctx.empty 3).length) classClosed.admission

theorem compCompileAudit : compCompiled.audit 2
    (RichGentzen.translate (Ctx.empty 2) compClosed.admission.conclusion) = true :=
  compileAudit (by decide) compClosed.admission

theorem compAccepted : RichGentzen.pairCheck (Ctx.empty 2) compCut compNormalized = true :=
  paired (by decide) compClosed.admission
theorem inductionAccepted : RichGentzen.pairCheck (Ctx.empty 2) indClosed.proof indNormalized = true :=
  paired (by decide) indClosed.admission
theorem classAccepted : RichGentzen.pairCheck (Ctx.empty 3) classClosed.proof classNormalized = true :=
  paired (by decide) classClosed.admission
theorem exactRun : RichGentzen.Stock.run (Ctx.empty 2) compCut = some compNormalized :=
  agreesRun (by decide) compClosed.admission

#print axioms compCompileAudit
#print axioms compAccepted
#print axioms inductionAccepted
#print axioms classAccepted
#print axioms exactRun
end GuardedSequent.Tests.SourceAdmission
