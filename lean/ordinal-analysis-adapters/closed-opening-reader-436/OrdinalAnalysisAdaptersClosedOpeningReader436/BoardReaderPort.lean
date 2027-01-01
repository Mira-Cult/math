import OrdinalAnalysisAdaptersClosedOpeningReader436.BoardReaderWire
set_option autoImplicit false
namespace Aperture.Graded.Port.DirectReader
open ParameterFreeReaders Checked

abbrev X := Ty.var 0
abbrev O := valueType .out
abbrev N := valueType Form.numeral
abbrev F := Ty.arr X X
abbrev NumBody := Ty.arr F F
abbrev StepForm := Form.arr (.slot 0) (.slot 0)
abbrev NumBodyForm := Form.arr StepForm StepForm

def observe {Γ : List Ty} (v : Checked Γ O) : Checked Γ .nat :=
 tick (app v (num 0))

/-- One actual n-loop template, parameterized by the numerical value
received from the board. Its nested Rec runs at the opened type X. -/
def numeralMaker : Checked [] (.arr .nat N) :=
 let pfX : X.parameterFree := trivial
 let pfF : F.parameterFree := ⟨trivial,trivial⟩
 let pfB : NumBody.parameterFree := ⟨pfF,pfF⟩
 let f : Checked [X,.nat,X,F,X,.nat] F := var 3 rfl pfF
 let a : Checked [X,.nat,X,F,X,.nat] X := top pfX
 let stepBody := tick (app (app (appendEnv (pad StepForm 1 (by decide)) _) f) a)
 let step := lam (A:=.nat) trivial (lam pfX stepBody)
 let n : Checked [X,F,X,.nat] .nat := var 3 rfl trivial
 let x : Checked [X,F,X,.nat] X := top pfX
 let loops := recur n x step
 let iter := lam pfX (tick (letIn loops (tick (top pfX))))
 let second := lam pfF (tick (app (appendEnv (pad StepForm 1 (by decide)) _) iter))
 let opened := tick (app (appendEnv (pad NumBodyForm 1 (by decide)) _) second)
 let poly := gen (Γ:=[.nat]) (A:=.arr X NumBody) (by
    simp [Ty.closedAt])
    (lam pfX opened)
 lam trivial poly

def rawPortGround : Checked [] O := lam trivial (num 0)

/-- The closed thunk operationally representing a raw dot call. Its
reply is a draw, followed by the actual numeral and observer terms. -/
def rawPortRequest : Checked [] (valueType Form.request) :=
 let fpf := valueTypePF (.arr Form.numeral .out) 0 (by decide)
 let q : Checked [.nat,.nat,valueType (.arr Form.numeral .out)] (valueType (.arr Form.numeral .out)) :=
   var 2 rfl fpf
 let n : Checked [.nat,.nat,valueType (.arr Form.numeral .out)] .nat := top trivial
 let arg := app (appendEnv (pad Form.numeral 0 (by decide)) _) (app (appendEnv numeralMaker _) n)
 let func := app (appendEnv (pad (.arr Form.numeral .out) 0 (by decide)) _) q
 let call := app func arg
 let returned := letIn call (observe (top (valueTypePF .out 0 (by decide))))
 let gate := lam (A:=.nat) trivial (letIn draw returned)
 lam fpf (tick gate)

def portGround : Checked [] O := app (pad .out 0 (by decide)) rawPortGround
def portRequest : Checked [] (valueType Form.request) :=
 app (pad Form.request 0 (by decide)) rawPortRequest

#print axioms numeralMaker
#print axioms rawPortRequest
#print axioms portGround
#print axioms portRequest
end Aperture.Graded.Port.DirectReader
