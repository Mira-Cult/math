import OrdinalAnalysisAdaptersPAClockReflection436.ClockMacroFinalLeft
import OrdinalAnalysisAdaptersPAClockReflection436.ClockProofAtRecursor

/-! Actual finite primitive-recursive shared binder namespaces for the
independent original finite-cut proof templates. The bounds include
every pre-specialization raw formula needed by its parity proof. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace OrdinalAnalysis.PAReflection.Source
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck PALogic.Spec.PA.Certificate.NumericalCheck.Model
open PALogic.Schematic.Numeric
open OrdinalAnalysis.PAReflection.Source.At
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Aperture.PRA.Model M] {k : Nat}

def boundSum (xs : List (PR k)) : PR k := xs.foldr add .zero
def boundCodes (xs : List (PR k)) : PR k := inc (boundSum xs)

theorem boundSumLe (xs : List (PR k)) (f : PR k) (v : Fin k→M) (h : f∈xs) :
    eval f v≤ₚeval (boundSum xs) v := by
  induction xs with
  | nil=>simp at h
  | cons a xs ih=>
    rw [boundSum,List.foldr_cons,addE]
    rcases List.mem_cons.mp h with e|e
    · rw [e];exact leParts _ _
    · exact leTrans (ih e) (leParts' _ _)
theorem boundCodesLt (xs : List (PR k)) (f : PR k) (v : Fin k→M) (h : f∈xs) :
    eval f v<ₚeval (boundCodes xs) v := by
  rw [boundCodes,incE]
  exact leSucc (boundSumLe xs f v h)

def templateCode (p : Form) (a : PR k) : PR k := one (formula p) a
def shiftCode (i : Nat) (a : PR k) : PR k := one (PALogic.Schematic.Numeric.shifted i) a
def jumpIntermediateCode (n a : PR k) : PR k :=
  instNumeralForm (shiftCode 1 a) (templateCode jumpSource a) n
def missingIntermediateCode (n a : PR k) : PR k :=
  instNumeralForm (shiftCode 1 a) (templateCode missingSource a) n

theorem templateCodeRaw (p : Form) (a : PR k) (v : Fin k→M) :
    eval (raw (templateCode p a)) v=rawForm (va (eval a v)) p := by
  rw [rawModel,templateCode,oneE]
  rfl
theorem shiftCodeEval (i : Nat) (a : PR k) (v : Fin k→M) :
    eval (shiftCode i a) v=varName (va (eval a v)) i := by rw [shiftCode,oneE];rfl
theorem jumpIntermediateEval (n a : PR k) (v : Fin k→M) :
    eval (raw (jumpIntermediateCode n a)) v=jumpIntermediateM (eval n v) (eval a v) := by
  rw [rawModel,jumpIntermediateCode,instNumeralFormRaw,shiftCodeEval,templateCode,oneE]
  rfl

theorem missingIntermediateEval (n : M) :
    eval (raw (missingIntermediateCode (.proj 0) (dummy : PR 1))) (va n)=missingIntermediateM n := by
  rw [rawModel,missingIntermediateCode,instNumeralFormRaw,shiftCodeEval,templateCode,oneE,Equations.proj]
  rfl

def baseInputs : List (PR 1) :=
  let a : PR 1 := .proj 0
  [raw a,raw (baseForm a),raw (two goalPR .zero a),raw (templateCode goalSource a),shiftCode 1 a]
def baseOffset : PR 1 := boundCodes baseInputs

def leftInputs : List (PR 2) :=
  let j : PR 2 := .proj 0
  let a : PR 2 := .proj 1
  let q := two jumpPR (inc j) a
  [raw a,raw (macroAllCode stepBodyMacro a),raw (templateCode jumpSource a),
   raw (jumpIntermediateCode (inc j) a),shiftCode 0 a,shiftCode 1 a,
   raw q,raw (templateCode goalSource q),shiftCode 1 q,
   raw (two goalPR j q),raw (impLeft (stepForm j a))]
def leftOffset : PR 2 := boundCodes leftInputs

def rightInputs : List (PR 2) :=
  let j : PR 2 := .proj 0
  let a : PR 2 := .proj 1
  [raw a,raw (macroAllCode stepBodyMacro a),raw (templateCode goalSource a),
   shiftCode 1 a,raw (impRight' (stepForm j a)),raw (two goalPR (inc j) a)]
def rightOffset : PR 2 := boundCodes rightInputs

def finalLeftInputs : List (PR 1) :=
  let n : PR 1 := .proj 0
  let a : PR 1 := dummy
  let q := missingPR
  [raw a,raw (macroAllCode finalBodyMacro a),raw (templateCode missingSource a),
   raw (missingIntermediateCode n a),shiftCode 0 a,shiftCode 1 a,raw q,
   raw (templateCode goalSource q),shiftCode 1 q,raw (two goalPR (inc (inc (inc n))) q),raw finalLeftPR]
def finalLeftOffset : PR 1 := boundCodes finalLeftInputs

def actualLocalOffsets : At.LocalOffsets := ⟨baseOffset,leftOffset,rightOffset⟩

#print axioms boundCodesLt
end OrdinalAnalysis.PAReflection.Source
