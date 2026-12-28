import GuardedSequentEditor
open Z3Source
open StockSponsor.Live.Gentzen (Input)
open StockTheoryLeafEnvelope (Root)
open StockIndexedSourceScopedRoute (lookupScope)
open GuardedSequentEditor.Source
open GuardedSequentEditor.Patch

namespace GuardedSequentEditor.Tests

/-- Actual original cut at the authored first child under weakening. -/
def localCut : Pf := .cut .bot (.wkR .bot (.id .bot)) (.wkL .bot (.id .bot))
def original : Pf := .wkL .bot localCut
def originalRoot : Root := ⟨Ctx.z2,original⟩
def input : Input 2 := ⟨by decide,originalRoot,rfl,⟨[.bot,.bot],[.bot]⟩,by decide⟩
def proposed : Pf := .id .bot

theorem actualAdmission : admit 2 originalRoot = some input :=
  admitted input

theorem actualCutEdit :
    (issue input [0] proposed).isSome = true := by decide

theorem actualInstalled :
    (issue input [0] proposed).map (fun e => e.after.root.original) =
      some (.wkL .bot proposed) := by decide

theorem wrongSequentRefused :
    (issue input [0] .botL).isSome = false := by decide

theorem badAddressRefused :
    (issue input [1] proposed).isSome = false := by decide

/-- A literal universal introduction: the selected operand is free in
the parent context only after the authored binder pushes its sort. -/
def eqBody : Fm := .eq .nat (.var .nat 0) (.var .nat 0)
def reflBody : Pf := .eqRefl .nat (.var .nat 0)
def binderProof : Pf := .allR .nat eqBody ⟨[],[]⟩ reflBody
def binderInput : Input 2 :=
  Input.closedInput (by decide) (.all .nat eqBody) binderProof (by decide)
def binderReplacement : Pf := .ctrR (.wkR eqBody reflBody)

theorem binderEdit : (issue binderInput [0] binderReplacement).isSome = true := by decide

theorem binderInstalled :
    (issue binderInput [0] binderReplacement).map (fun e =>
      lookupScope e.after.root [0]) =
      some (some (Ctx.z2.push .nat,binderReplacement)) := by decide

theorem freeIndexAtRootRejected :
    (admit 2 ⟨Ctx.z2,binderReplacement⟩).isSome = false := by decide

theorem wrongCeilingRejected : (admit 1 originalRoot).isSome = false := by decide

/-- The general certificate, not only these concrete checked examples. -/
example {k : Nat} {i : Input k} {a : Site} {r : Pf} (e : Edit i a r) :
    e.after.goal = i.goal ∧ e.after.sequent = i.sequent ∧
      lookupScope e.after.root a =
        some (LaverNativeSourcePatch.pathCtx i.root.context e.frames,r) :=
  ⟨e.sameGoal,e.sameSequent,e.afterLookup⟩

#print axioms actualCutEdit
#print axioms actualInstalled
#print axioms binderEdit
#print axioms binderInstalled
#print axioms wrongSequentRefused
end GuardedSequentEditor.Tests
