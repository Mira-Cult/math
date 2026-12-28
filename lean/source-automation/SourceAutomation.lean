import ArithmeticProofPlans.View
import GuardedSequentEditor.Automation.ScopedPlan
import GuardedSequentEditor.Automation.RouteMetadata
import GuardedSequentEditor.Draft.Root

set_option autoImplicit false
namespace SourceAutomation
open Z3Source
open StockLazyShellLocal (Handle)
open StockTheoryLeafEnvelope (Root Cursor)
open StockIndexedCutTree (Frame)
open ProofPlans.Source (Goal Checked inspect)
open GuardedSequentEditor.Automation.Route (Receipt issue)

/-- Select already checked backward evidence in its actual obligation
order. No check is rerun by this indexed projection. -/
def evidenceAt : (gs : List Goal) → ProofPlans.Evidence Checked gs →
    Nat → Option (Σ g : Goal, Checked g)
  | [],_,_ => none
  | g::_,e,0 => some ⟨g,e.1⟩
  | _::gs,e,n+1 => evidenceAt gs e.2 n

/-- A local forward route and its matching already checked backward
premise. The two structural identities relate the independent
generators; no well-formedness, source inference or lookup theorem is
assumed beyond the actual input proof's checked evidence. -/
structure Joined {cached : Unit → Option Seq} {c : Cursor} {arm : Nat}
    (r : Receipt cached c arm) where
  goal : Goal
  checked : Checked goal
  contextEq : r.next.ctx = goal.ctx
  proofEq : r.next.proof = checked.val

def join {cached : Unit → Option Seq} {c : Cursor} {arm : Nat}
    (r : Receipt cached c arm) (e : Σ g : Goal, Checked g) : Option (Joined r) :=
  if h : r.next.ctx = e.1.ctx then
    if h' : r.next.proof = e.2.val then some ⟨e.1,e.2,h,h'⟩ else none
  else none

theorem Joined.childInfer {cached : Unit → Option Seq} {c : Cursor} {arm : Nat}
    {r : Receipt cached c arm} (j : Joined r) :
    infer r.next.ctx r.next.proof = some j.goal.seq := by
  rw [j.contextEq,j.proofEq]
  exact j.checked.property

/-- The exact old move and exact child source inference emerge together
from the two existing verified generators. -/
theorem Joined.sourceChild {cached : Unit → Option Seq} {c : Cursor} {arm : Nat}
    {r : Receipt cached c arm} (j : Joined r) :
    StockTheoryLeafEnvelope.moveWith cached c arm = some r.next ∧
      infer r.next.ctx r.next.proof = some j.goal.seq ∧
      r.next.sourcePath = c.sourcePath ++ [arm] :=
  ⟨r.original,j.childInfer,r.fields.2.2.1⟩

-- Recursive navigation need not construct intermediate signed Handles.
def originStep {R : Root} (u : StockLazyShellLocal.Origin R) (arm : Nat) :
    Option (Σ r : Receipt (fun _ => some u.header) u.cursor arm, Joined r) := do
  let original : Checked ⟨u.cursor.ctx,u.header⟩ := ⟨u.cursor.proof,u.checked⟩
  let v ← inspect original
  let e ← evidenceAt v.plan.obligations v.supplied arm
  let r ← issue (fun _ => some u.header) u.cursor arm
  let j ← join r e
  pure ⟨r,j⟩

/-- The high-level input is just an actual admitted handle and authored arm.
Backward inspect checks original local proof and generates its immediate
typed evidence; forward issue generates the same original child cursor.
Only the exact context/child identity is compared during the join, and no
additional source infer run is needed to produce childInfer. -/
def generate {R : Root} {k : Nat} {F : Frame} (u : Handle R k F) (arm : Nat) :
    Option (Σ r : Receipt (fun _ => some u.source.header) u.source.cursor arm, Joined r) :=
  originStep u.source arm

end SourceAutomation

namespace SourceAutomation
open Z3Source
open StockSponsor.Live.Gentzen (Input)
open StockLazyShellLocal (Origin)
open StockTheoryLeafEnvelope (Root Cursor)
open GuardedSequentEditor.Automation.Route (Receipt issue effect)
open GuardedSequentEditor.Automation (Recipe Goal)
open LaverNativeSourcePatch (Frame extractPath pathCtx)
open ProofPlans.Source (Checked inspect)
open GuardedSequentEditor.Patch (Edit)

/-- Retain the actual per-step receipt and joined source proof, not just
the final numerical metadata. Each successor is the actual Origin.kid. -/
inductive Trace {R : Root} : Origin R → List Nat → Origin R → Type where
  | nil (u : Origin R) : Trace u [] u
  | cons {u : Origin R} {a : Nat} {as : List Nat} {z : Origin R}
      (s : Σ r : Receipt (fun _ => some u.header) u.cursor a, Joined r)
      (rest : Trace (u.kid a s.1.next s.1.original s.2.goal.seq s.2.childInfer) as z) :
      Trace u (a::as) z

structure PathPacket {R : Root} (u : Origin R) (arms : List Nat) where
  finish : Origin R
  steps : Trace u arms finish
  frames : List Frame
  suffix : List Nat
  delta : Nat
  extraction : extractPath u.cursor.proof arms = some (frames,finish.cursor.proof)
  context : finish.cursor.ctx = pathCtx u.cursor.ctx frames
  originPath : finish.path = u.path ++ arms
  sourcePath : finish.cursor.sourcePath = u.cursor.sourcePath ++ arms
  targetPath : finish.cursor.targetPath = u.cursor.targetPath ++ suffix
  binderCount : finish.cursor.binders.length = u.cursor.binders.length + delta

def route {R : Root} (u : Origin R) (arms : List Nat) : Option (PathPacket u arms) :=
  match arms with
  | [] => some ⟨u,.nil u,[],[],0,rfl,rfl,by simp,by simp,by simp,by simp⟩
  | a::as => do
    let s ← originStep u a
    let v := u.kid a s.1.next s.1.original s.2.goal.seq s.2.childInfer
    let p ← route v as
    pure {
      finish := p.finish
      steps := .cons s p.steps
      frames := s.1.frame :: p.frames
      suffix := (effect s.1.frame).suffix ++ p.suffix
      delta := (effect s.1.frame).delta + p.delta
      extraction := by
        unfold extractPath
        rw [s.1.splitEq]
        have e := p.extraction
        change extractPath s.1.next.proof as = _ at e
        rw [s.1.fields.2.1] at e
        simp [e]
      context := by
        rw [p.context]
        change pathCtx s.1.next.ctx p.frames = _
        rw [s.1.fields.1]
        rfl
      originPath := by
        rw [p.originPath]
        change (u.path ++ [a]) ++ as = _
        simp
      sourcePath := by
        rw [p.sourcePath]
        change s.1.next.sourcePath ++ as = _
        rw [s.1.fields.2.2.1]
        simp
      targetPath := by
        rw [p.targetPath]
        change s.1.next.targetPath ++ p.suffix = _
        rw [s.1.fields.2.2.2.1]
        simp [List.append_assoc]
      binderCount := by
        rw [p.binderCount]
        change s.1.next.binders.length + p.delta = _
        rw [s.1.fields.2.2.2.2,Nat.add_assoc]
    }

-- Actual terminal proof replaces the second traversal of prepare.
structure EditPacket {k : Nat} (i : Input k) (arms : List Nat) (recipe : Recipe) where
  path : PathPacket i.handle.source arms
  replacement : Pf
  built : recipe.compile path.finish.cursor.proof path.finish.header = some replacement

def preparePath {k : Nat} (i : Input k) (arms : List Nat) (recipe : Recipe) :
    Option (EditPacket i arms recipe) := do
  let path ← route i.handle.source arms
  match h : recipe.compile path.finish.cursor.proof path.finish.header with
  | none => none
  | some replacement => some ⟨path,replacement,h⟩

def EditPacket.goals {k : Nat} {i : Input k} {arms : List Nat} {recipe : Recipe}
    (p : EditPacket i arms recipe) : List Goal :=
  recipe.literals.map fun q => ⟨p.path.finish.cursor.ctx,q,p.path.finish.header⟩

def EditPacket.finish {k : Nat} {i : Input k} {arms : List Nat} {recipe : Recipe}
    (p : EditPacket i arms recipe)
    (leaves : ∀ q ∈ recipe.literals,
      infer p.path.finish.cursor.ctx q = some p.path.finish.header) :
    Edit i arms p.replacement := by
  have old := p.path.finish.checked
  have new := GuardedSequentEditor.Automation.Recipe.sound old p.built leaves
  rw [p.path.context] at old new
  exact ⟨p.path.frames,p.path.finish.cursor.proof,p.path.finish.header,
    p.path.extraction,old,new⟩

def EditPacket.checked {k : Nat} {i : Input k} {arms : List Nat} {recipe : Recipe}
    (p : EditPacket i arms recipe) := p.goals.all Goal.check

theorem EditPacket.checkedExact {k : Nat} {i : Input k} {arms : List Nat}
    {recipe : Recipe} (p : EditPacket i arms recipe) :
    p.checked = true ↔ ∀ q ∈ recipe.literals,
      infer p.path.finish.cursor.ctx q = some p.path.finish.header := by
  simp [EditPacket.checked,EditPacket.goals,List.all_eq_true,Goal.checkExact,Goal.holds]

def EditPacket.close {k : Nat} {i : Input k} {arms : List Nat} {recipe : Recipe}
    (p : EditPacket i arms recipe) (h : p.checked = true) : Edit i arms p.replacement :=
  p.finish (p.checkedExact.mp h)

theorem EditPacket.preserves {k : Nat} {i : Input k} {arms : List Nat} {recipe : Recipe}
    (p : EditPacket i arms recipe) (h : p.checked = true) :
    let e := p.close h
    e.after.root.context = i.root.context ∧ e.after.sequent = i.sequent ∧
    e.after.goal = i.goal ∧
    StockIndexedSourceScopedRoute.lookupScope e.after.root arms =
      some (p.path.finish.cursor.ctx,p.replacement) := by
  let e := p.close h
  exact ⟨e.sameContext,e.sameSequent,e.sameGoal,by
    rw [p.path.context]
    exact e.afterLookup⟩

theorem EditPacket.exactIssue {k : Nat} {i : Input k} {arms : List Nat} {recipe : Recipe}
    (p : EditPacket i arms recipe) (h : p.checked = true) :
    GuardedSequentEditor.Patch.issue i arms p.replacement = some (p.close h) :=
  GuardedSequentEditor.Patch.issueOfEdit _

/-- Only explicit literal recipe leaves remain as caller obligations.
The routine structural and scope evidence is already in the packet. -/
def EditPacket.remainingGoals {k : Nat} {i : Input k} {arms : List Nat}
    {recipe : Recipe} (p : EditPacket i arms recipe) : List Goal :=
  p.goals.filter fun g => !g.check

inductive Outcome {k : Nat} (i : Input k) (arms : List Nat) (recipe : Recipe) where
  | rejected
  | residual (p : EditPacket i arms recipe) (fails : p.checked = false)
  | accepted (p : EditPacket i arms recipe) (passes : p.checked = true)

/-- One call for concrete clients; symbolic clients can use preparePath
and finish with a proof of exactly the generated literal goals. -/
def run {k : Nat} (i : Input k) (arms : List Nat) (recipe : Recipe) :
    Outcome i arms recipe :=
  match preparePath i arms recipe with
  | none => .rejected
  | some p => if h : p.checked = true then .accepted p h
              else .residual p (Bool.eq_false_iff.mpr h)

def Outcome.certificate {k : Nat} {i : Input k} {arms : List Nat} {recipe : Recipe} :
    Outcome i arms recipe → Option (Σ p, Edit i arms p)
  | .accepted p h => some ⟨p.replacement,p.close h⟩
  | _ => none

def Outcome.result {k : Nat} {i : Input k} {arms : List Nat} {recipe : Recipe}
    (o : Outcome i arms recipe) : Option (Input k) :=
  o.certificate.map fun p => p.2.after

def Outcome.remainingGoals {k : Nat} {i : Input k} {arms : List Nat} {recipe : Recipe} :
    Outcome i arms recipe → List Goal
  | .residual p _ => p.remainingGoals
  | _ => []

def Outcome.isRejected {k : Nat} {i : Input k} {arms : List Nat} {recipe : Recipe} :
    Outcome i arms recipe → Bool
  | .rejected => true
  | _ => false

/-- Even a concrete caller using only run/result inherits the original
source admission and exact root judgment. -/
theorem Outcome.resultPreserves {k : Nat} {i j : Input k} {arms : List Nat}
    {recipe : Recipe} (o : Outcome i arms recipe) (h : o.result = some j) :
    j.root.context = i.root.context ∧ j.sequent = i.sequent ∧ j.goal = i.goal := by
  cases o with
  | rejected => simp [Outcome.result,Outcome.certificate] at h
  | residual p f => simp [Outcome.result,Outcome.certificate] at h
  | accepted p f =>
    simp [Outcome.result,Outcome.certificate] at h
    subst j
    exact ⟨(p.close f).sameContext,(p.close f).sameSequent,(p.close f).sameGoal⟩

#print axioms Outcome.resultPreserves
#print axioms route
#print axioms EditPacket.finish
#print axioms EditPacket.preserves
end SourceAutomation

