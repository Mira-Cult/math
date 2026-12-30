import FiniteOrderCollapsing.Lazy.GeneralProof
namespace FlatBH.GeneralProof
open Z3Source
open FiniteTrace

-- A genuinely third-sort statement: there exists the class of all real
-- codes for well-founded binary relations on the natural numbers.
namespace Example

def pair (a b : NumTm) : NumTm := .add (.mul (.add a b) (.add a b)) a

/-- Every nonempty set Y has an R-minimal element. R is the free real
at index 1 while Y is the bound real at index 0. -/
def wfPhi : Fm := .all .real (.imp (.ex .nat (.memN (.var 0) 0))
  (.ex .nat (.and (.memN (.var 0) 0)
    (.all .nat (.imp (.memN (.var 0) 0) (.neg (.memN (pair (.var 0) (.var 1)) 1)))))))

def proof : Pf := .comp .real wfPhi
def statement : Fm := compFormula .real wfPhi

theorem z3Checked : infer (Ctx.empty 3) proof = some ⟨[],[statement]⟩ := by decide
theorem z2Rejected : infer (Ctx.empty 2) proof = none := by decide

def input : Input 3 := ⟨statement,proof,z3Checked⟩

theorem checkedBound : bound? 3 proof statement = some (bound input) := accepted input
theorem legalBound : Surface.valid 1 (bound input) = true := legal input

#eval (bound? 3 proof statement).map Surface.level
#eval FiniteTrace.OperatorCertificate.actualGrade (FiniteTrace.OperatorCertificate.extract (sourceTyping input))
-- First 12 actual source transitions, inspecting the tag paths (not ordinal ranks).
#eval (run input 2 12).length
#eval traceTags input 2 12
#eval LazyMajorant.auditPath (sourceProgram input) (run input 2 12)
#eval (run input 2 128).length
#eval traceTags input 2 128
#eval ((run input 2 128).getLast?).map (fun s => match s with | .ret _ .done => true | _ => false)
#eval LazyMajorant.auditPath (sourceProgram input) (run input 2 128)
#eval (do let x ← descentMark input (LazyMajorant.Shadow.start (sourceProgram input)); let s ← LazyMajorant.sourceStep 2 (LazyMajorant.Shadow.start (sourceProgram input)); let y ← descentMark input s; return LazyFlat.compare y x)
theorem literalLazyBound : lazyBound? 3 proof statement = some (lazyBound input) := lazyBoundAccepted input
theorem literalLazyLegal : ordinalValid 1 (lazyBound input) = true := lazyBoundLegal input
-- Compare two actual terms in the same pure two-constructor lazy notation.
#eval (do let x ← lazyMark input (LazyMajorant.Shadow.start (sourceProgram input)); let s ← LazyMajorant.sourceStep 2 (LazyMajorant.Shadow.start (sourceProgram input)); let y ← lazyMark input s; return ordinalCompare y x)
#print axioms literalLazyBound
#print axioms literalLazyLegal
#print axioms z3Checked
#print axioms z2Rejected
#print axioms checkedBound
#print axioms legalBound
end Example
end FlatBH.GeneralProof
