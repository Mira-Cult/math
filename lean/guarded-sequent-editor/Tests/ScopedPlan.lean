import GuardedSequentEditor.Automation.ScopedPlan
open Z3Source
open StockSponsor.Live.Gentzen (Input)
open StockTheoryLeafEnvelope (Root)
open StockIndexedSourceScopedRoute (lookupScope)
open GuardedSequentEditor.Patch
open GuardedSequentEditor.Automation

namespace ScopedPlanFixture

-- The actual old checked editor fixtures; same original source and goals.
def localCut : Pf := .cut .bot (.wkR .bot (.id .bot)) (.wkL .bot (.id .bot))
def original : Pf := .wkL .bot localCut
def originalRoot : Root := ⟨Ctx.z2,original⟩
def input : Input 2 := ⟨by decide,originalRoot,rfl,⟨[.bot,.bot],[.bot]⟩,by decide⟩
def eqBody : Fm := .eq .nat (.var .nat 0) (.var .nat 0)
def reflBody : Pf := .eqRefl .nat (.var .nat 0)
def binderProof : Pf := .allR .nat eqBody ⟨[],[]⟩ reflBody
def binderInput : Input 2 := Input.closedInput (by decide) (.all .nat eqBody) binderProof (by decide)
def binderReplacement : Pf := .ctrR (.wkR eqBody reflBody)

-- Explicit certificate construction baselines for the same edited proof.
def manualCut : Edit input [0] (.id .bot) :=
  ⟨[.wkL .bot], localCut, ⟨[.bot],[.bot]⟩, rfl, by decide, by decide⟩

def manualBinder : Edit binderInput [0] binderReplacement :=
  ⟨[.allR .nat eqBody ⟨[],[]⟩], reflBody, ⟨[],[eqBody]⟩,
    rfl, by decide, by decide⟩

def manualComposed : Edit input [0] (.ctrL (.wkL .bot (.ctrR (.wkR .bot (.id .bot))))) :=
  ⟨[.wkL .bot], localCut, ⟨[.bot],[.bot]⟩, rfl, by decide, by decide⟩

-- High-level authored arguments: no conclusion, local context, raw
-- replacement proof or local scope/wf proof supplied by the author.
def cutPlan := run input [0] .identity
def binderPlan := run binderInput [0] (.padRight .retain)
def composedPlan := run input [0] (.padLeft (.padRight .identity))

example : cutPlan.result.map (fun j => j.root.original) = some manualCut.after.root.original := rfl
example : binderPlan.result.map (fun j => j.root.original) = some manualBinder.after.root.original := rfl
example : composedPlan.result.map (fun j => j.root.original) = some manualComposed.after.root.original := rfl

example : cutPlan.result.map (fun j => j.root.original) = some (.wkL .bot (.id .bot)) := rfl
example : binderPlan.result.map (fun j => lookupScope j.root [0]) =
    some (some (Ctx.z2.push .nat,binderReplacement)) := rfl
example : cutPlan.result.map Input.goal = some input.goal := rfl
example : composedPlan.result.map Input.goal = some input.goal := rfl
example : cutPlan.generatedGoals = [] ∧ binderPlan.generatedGoals = [] ∧ composedPlan.generatedGoals = [] :=
  ⟨rfl,rfl,rfl⟩

-- Exact same old root after a retained identity edit; not strict descent.
def retained := run input [0] .retain
example : retained.result.map (fun j => j.root.original) = some input.root.original := rfl

-- Same literal replacement, exact different binder context:
-- one checked generated obligation under the binder, one failed residual
-- at the parent. The original source checker, not a custom name heuristic,
-- rejects the free index.
def literalChild := run binderInput [0] (.literal binderReplacement)
def captureRoot := run binderInput [] (.literal binderReplacement)
example : literalChild.generatedGoals =
    [⟨Ctx.z2.push .nat,binderReplacement,⟨[],[eqBody]⟩⟩] := rfl
example : literalChild.remainingGoals = [] := rfl
example : literalChild.result.map (fun j => j.root.original) = some manualBinder.after.root.original := rfl
example : captureRoot.remainingGoals =
    [⟨Ctx.z2,binderReplacement,binderInput.sequent⟩] := rfl
example : captureRoot.remainingGoals.map Goal.observed = [none] := rfl
example : captureRoot.result.isNone = true := rfl
example : captureRoot.failure = none := rfl

-- A missing path or shape cannot generate a valid plan at all. Distinguish
-- this from a real generated literal obligation failing its local checker.
example : (run input [1] .identity).failure = some .address := rfl
example : (run binderInput [] .identity).failure = some .unsupportedRecipe := rfl
example : (run binderInput [0] (.padLeft .retain)).failure = some .unsupportedRecipe := rfl
example : (run binderInput [] .identity).remainingGoals = [] := rfl
example : (run input [0] (.literal .botL)).remainingGoals.length = 1 := rfl

-- Original theorem-shaped exact issuance and enclosing conclusion, using
-- the generated certificate rather than manually proving three sideconditions.
theorem cutOriginalIssue : (issue input [0] (.id .bot)).isSome = true := by
  obtain ⟨c,h⟩ := Option.isSome_iff_exists.mp (show cutPlan.certificate.isSome = true from rfl)
  have e : c.1 = .id .bot := by
    have m := congrArg (Option.map Sigma.fst) h
    exact (Option.some.inj m).symm
  exact (issueExact input [0] (.id .bot)).mpr ⟨e ▸ c.2⟩

#print axioms manualCut
#print axioms manualBinder
#print axioms cutOriginalIssue
end ScopedPlanFixture
