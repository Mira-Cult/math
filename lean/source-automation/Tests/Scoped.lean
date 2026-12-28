import SourceAutomation

set_option autoImplicit false
namespace SourceAutomation
open Z3Source
namespace Fixture
open StockSponsor.Live.Gentzen (Input)

def A : Fm := .eqN (.var 0) (.var 0)
def ambientChild : Pf := .wkL (.eqN (.var 1) (.var 1)) (.eqRefl .nat (.num (.var 0)))
def ambient : Input 2 := ⟨by decide,⟨[1,0],.allR .nat A ⟨[A],[]⟩ ambientChild⟩,
    rfl,⟨[A],[.all .nat A]⟩,by decide⟩
def existential : Input 2 := ⟨by decide,⟨Ctx.z2,.exL .nat .bot ⟨[],[]⟩ .botL⟩,
    rfl,⟨[.ex .nat .bot],[]⟩,by decide⟩
def cut : Input 2 := ⟨by decide,⟨Ctx.z2,.cut .bot (.wkR .bot (.id .bot)) (.wkL .bot (.id .bot))⟩,
    rfl,⟨[.bot],[.bot]⟩,by decide⟩

def allChild := generate ambient.handle 0
def exChild := generate existential.handle 0
def leftCut := generate cut.handle 0
def rightCut := generate cut.handle 1

example : allChild.map (fun t => t.2.goal) =
    some ⟨[2,0],⟨[.eqN (.var 1) (.var 1)],[A]⟩⟩ := by decide
example : allChild.map (fun t => t.1.next.sourcePath) = some [0] := by decide
example : allChild.map (fun t => t.1.next.proof) = some ambientChild := by decide
example : exChild.map (fun t => t.2.goal) =
    some ⟨Ctx.z2.push .nat,⟨[.bot],[]⟩⟩ := by decide
example : leftCut.map (fun t => t.2.goal) =
    some ⟨Ctx.z2,⟨[.bot],[.bot,.bot]⟩⟩ := by decide
example : rightCut.map (fun t => t.2.goal) =
    some ⟨Ctx.z2,⟨[.bot,.bot],[.bot]⟩⟩ := by decide

/-- Extract the actual computed proof evidence and attempt to use the
wrong original arm. The raw proofs differ despite a common parent. -/
def crossArm : Option Bool := do
  let l ← leftCut
  let r ← rightCut
  pure (join l.1 ⟨r.2.goal,r.2.checked⟩).isSome
example : crossArm = some false := by decide
def crossScope : Option Bool := do
  let l ← allChild
  let r ← leftCut
  pure (join l.1 ⟨r.2.goal,r.2.checked⟩).isSome
example : crossScope = some false := by decide
example : (generate ambient.handle 1).isNone = true := by decide

-- Proof terms are recovered as actual checked child inference, not merely
-- an independently computed numeral or a Boolean acceptance.
def allPacket := allChild.get (by decide)
theorem actualAllChildInference :
    infer allPacket.1.next.ctx allPacket.1.next.proof = some allPacket.2.goal.seq :=
  allPacket.2.childInfer

#print axioms Joined.sourceChild
#print axioms actualAllChildInference
end Fixture
end SourceAutomation

namespace SourceAutomation.MultiFixture
open GuardedSequentEditor.Patch (Edit)
open Z3Source
open StockSponsor.Live.Gentzen (Input)
open GuardedSequentEditor.Automation (Recipe)
def B : Fm := .eqN (.var 0) (.var 0)
def terminal : Pf := .eqRefl .nat (.num (.var 0))
def inner : Pf := .cut .bot (.wkR .bot terminal) (.wkR B .botL)
def nestedPf : Pf :=
  .allR .nat (.all .nat B) ⟨[],[]⟩ (.allR .nat B ⟨[],[]⟩ inner)
def nested : Input 2 := ⟨by decide,⟨Ctx.z2,nestedPf⟩,rfl,
  ⟨[],[.all .nat (.all .nat B)]⟩,by decide⟩
def authored := [0,0,0,0]
def proposal := preparePath nested authored (.padRight .retain)
def ready := proposal.get (by decide)
example : ready.path.finish.cursor.ctx = [2,0] := by decide
example : ready.path.delta = 2 := by decide
example : ready.path.finish.cursor.sourcePath = authored := by decide
example : ready.path.finish.cursor.binders.length = 2 := by decide
example : ready.path.finish.cursor.targetPath =
    [0,0,0,0,0,0,0,0,0,0,0,0,0] := by decide
example : ready.path.finish.cursor.proof = terminal := by decide
example : ready.path.finish.header = ⟨[],[B]⟩ := by decide
example : ready.goals = [] := by decide
def edited := ready.close (by decide)
theorem originalNestedGoal :
    edited.after.root.context = nested.root.context ∧
    edited.after.sequent = nested.sequent ∧ edited.after.goal = nested.goal ∧
    StockIndexedSourceScopedRoute.lookupScope edited.after.root authored =
      some (ready.path.finish.cursor.ctx,ready.replacement) :=
  ready.preserves (by decide)
-- Matched actual old Edit-constructor proof at the same concrete site.
def manual : Edit nested authored (.ctrR (.wkR B terminal)) :=
  ⟨[.allR .nat (.all .nat B) ⟨[],[]⟩,.allR .nat B ⟨[],[]⟩,
    .cutLeft .bot (.wkR B .botL),.wkR .bot],
    terminal,⟨[],[B]⟩,rfl,by decide,by decide⟩
example : edited.after.root.original = manual.after.root.original := by decide
theorem actualOldIssue :
    GuardedSequentEditor.Patch.issue nested authored ready.replacement = some edited :=
  ready.exactIssue (by decide)
example : (preparePath nested [0,1,0] .retain).isNone = true := by decide
example : (preparePath nested [0,0,0,0,0] .retain).isNone = true := by decide
-- Same authored leaf but use a term referring outside both opened binders.
def capture := (preparePath nested authored (.literal (.eqRefl .nat (.num (.var 2))))).get (by decide)
example : capture.goals.length = 1 := by decide
example : capture.checked = false := by decide
example : capture.goals.map (fun g => g.observed) = [none] := by decide

-- Reusable one-call concrete API, not an example-specific wrapper.
def automatic := SourceAutomation.run nested authored (.padRight .retain)
example : automatic.remainingGoals = [] := by decide
example : automatic.isRejected = false := by decide
example : automatic.result.map (fun i => i.root.original) = some edited.after.root.original := by decide
def badRoute := SourceAutomation.run nested [0,1,0] .retain
example : badRoute.isRejected = true := by decide
example : badRoute.result.isNone = true := by decide
def badLiteral := SourceAutomation.run nested authored (.literal (.eqRefl .nat (.num (.var 2))))
example : badLiteral.isRejected = false := by decide
example : badLiteral.remainingGoals.length = 1 := by decide
example : badLiteral.result.isNone = true := by decide
#print axioms originalNestedGoal
end SourceAutomation.MultiFixture
