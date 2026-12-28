import ArithmeticCalculus
import ArithmeticCalculus.Embedding
import ArithmeticCalculus.Support
import ArithmeticCalculus.Embedding
import ArithmeticCalculus.Scope

/-! Tests use actual original proof constructors and executable inference. -/
namespace ArithmeticCalculus.Tests

def realPhi : Fm := .eqN (.var 0) .zero
def realProof : Pf := .comp .nat realPhi
def realConclusion : Fm := compFormula .nat realPhi

def classPhi : Fm := .all .cls (.imp (.memR 0 0) (.memR 0 0))
def classProof : Pf := .comp .real classPhi

example : (admit Ctx.z2 realProof).isSome = true := by decide
example : (admit Ctx.z2 classProof).isSome = false := by decide
example : (admit Ctx.z3 classProof).isSome = true := by decide
example : (admitClosed 2 realProof realConclusion).isSome = true := by decide
example : (admitClosed 1 realProof realConclusion).isSome = false := by decide
example : (admitClosed 2 realProof .bot).isSome = false := by decide

def realClosed : ClosedDerivation 2 realConclusion := ⟨realProof, by decide⟩
def realClosedHigher : ClosedDerivation 4 realConclusion := realClosed.embedAbove (by decide)
example : realClosedHigher.proof = realProof := rfl
example : realConclusion.wf (Ctx.empty 4) = true := realClosedHigher.wf

example : uniformCheck (Z3Source.Pf.comp .nat realPhi) =
  Z3Source.Support.inferOmega realProof := rfl
example : Z3Source.infer Z3Source.Ctx.z2 realProof = some ⟨[], [realConclusion]⟩ := by decide
example : Z3Source.infer Z3Source.Ctx.z3 realProof = some ⟨[], [realConclusion]⟩ :=
  Z3Source.infer_embedNext (by decide : Z3Source.infer Z3Source.Ctx.z2 realProof = some ⟨[], [realConclusion]⟩)

example : Z3Source.infer Ctx.z3 (.exL .real (.memN .zero 0)
    ⟨[], [.memN .zero 0]⟩ (.id (.memN .zero 0))) = none :=
  Z3Source.exL_rejects_escape

#check @Z3Source.Support.finiteSupport
#check @Z3Source.OpenWf.checked
#check @ArithmeticCalculus.ClosedDerivation.checked
#print axioms Z3Source.infer_embedNext
#print axioms Z3Source.OpenWf.checked
#print axioms ArithmeticCalculus.admit_retains
#print axioms ArithmeticCalculus.admitClosed_retains
#print axioms ArithmeticCalculus.uniform_admission_iff
#print axioms ArithmeticCalculus.Admission.wf
#print axioms ArithmeticCalculus.admitClosed_exact
#print axioms ArithmeticCalculus.ClosedDerivation.embedAbove
end ArithmeticCalculus.Tests
