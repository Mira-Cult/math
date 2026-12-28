import GuardedSequentEditor.Automation.Recipe

set_option autoImplicit false
namespace GuardedSequentEditor.Automation
open Z3Source
open StockSponsor.Live.Gentzen (Input)
open LaverNativeSourcePatch (Frame extractPath pathCtx)
open GuardedSequentEditor.Patch (Edit issueOfEdit)
open StockIndexedSourceScopedRoute (lookupScope)

/-- A generated object-language inference goal, with the *actual* local
binder context and required sequent. Its Proof is an ordinary Lean proof
of the literal original inference equation, not a new source axiom. -/
structure Goal where
  ctx : Ctx
  proof : Pf
  expected : Seq
  deriving Repr, DecidableEq

def Goal.holds (g : Goal) : Prop := infer g.ctx g.proof = some g.expected
def Goal.check (g : Goal) : Bool := decide (infer g.ctx g.proof = some g.expected)
theorem Goal.checkExact (g : Goal) : g.check = true ↔ g.holds := by
  simp [Goal.check,Goal.holds]

def Goal.observed (g : Goal) := infer g.ctx g.proof

inductive Failure where
  | address
  | originalPremise
  | unsupportedRecipe
  deriving Repr, DecidableEq

/-- Already discharged routine obligations: extraction at exact address,
scope construction from the actual zipper, old source inference and recipe
shape. No guessed premise/context/conclusion is an input to prepare. -/
structure Generated {k : Nat} (i : Input k) (a : Site) (r : Recipe) where
  frames : List Frame
  old : Pf
  premise : Seq
  replacement : Pf
  extracted : extractPath i.root.original a = some (frames,old)
  oldChecked : infer (pathCtx i.root.context frames) old = some premise
  built : r.compile old premise = some replacement

def Generated.localCtx {k : Nat} {i : Input k} {a : Site} {r : Recipe}
    (g : Generated i a r) := pathCtx i.root.context g.frames

def Generated.goals {k : Nat} {i : Input k} {a : Site} {r : Recipe}
    (g : Generated i a r) : List Goal :=
  r.literals.map fun p => ⟨g.localCtx,p,g.premise⟩

def Generated.check {k : Nat} {i : Input k} {a : Site} {r : Recipe}
    (g : Generated i a r) : Bool := g.goals.all Goal.check

def Generated.remaining {k : Nat} {i : Input k} {a : Site} {r : Recipe}
    (g : Generated i a r) := g.goals.filter fun h => !h.check

theorem Generated.checkExact {k : Nat} {i : Input k} {a : Site} {r : Recipe}
    (g : Generated i a r) : g.check = true ↔ ∀ p ∈ r.literals, infer g.localCtx p = some g.premise := by
  simp [Generated.check,Generated.goals,List.all_eq_true,Goal.checkExact,Goal.holds]

/-- The emitted derivation is a literal original-source Pf. A symbolic
caller can supply just the generated leaf proof; routine constructor and
root context/occurrence transport proofs are assembled here. -/
def Generated.finish {k : Nat} {i : Input k} {a : Site} {r : Recipe}
    (g : Generated i a r)
    (leafProofs : ∀ p ∈ r.literals, infer g.localCtx p = some g.premise) :
    Edit i a g.replacement :=
  ⟨g.frames,g.old,g.premise,g.extracted,g.oldChecked,
    Recipe.sound g.oldChecked g.built leafProofs⟩

def Generated.finishChecked {k : Nat} {i : Input k} {a : Site} {r : Recipe}
    (g : Generated i a r) (h : g.check = true) : Edit i a g.replacement :=
  g.finish (g.checkExact.mp h)

theorem Generated.exactIssue {k : Nat} {i : Input k} {a : Site} {r : Recipe}
    (g : Generated i a r) (h : g.check = true) :
    GuardedSequentEditor.Patch.issue i a g.replacement = some (g.finishChecked h) :=
  issueOfEdit _

theorem Generated.noLiteral {k : Nat} {i : Input k} {a : Site} {r : Recipe}
    (g : Generated i a r) (h : r.literals = []) : g.check = true := by
  simp [Generated.check,Generated.goals,h]

def prepare {k : Nat} (i : Input k) (a : Site) (r : Recipe) :
    Except Failure (Generated i a r) :=
  match e : extractPath i.root.original a with
  | none => .error .address
  | some (fs,old) =>
    match oldOK : infer (pathCtx i.root.context fs) old with
    | none => .error .originalPremise
    | some q =>
      match made : r.compile old q with
      | none => .error .unsupportedRecipe
      | some p => .ok ⟨fs,old,q,p,e,oldOK,made⟩

inductive Outcome {k : Nat} (i : Input k) (a : Site) (r : Recipe) where
  | rejected (reason : Failure)
  | residual (g : Generated i a r) (fails : g.check = false)
  | accepted (g : Generated i a r) (passes : g.check = true)

def run {k : Nat} (i : Input k) (a : Site) (r : Recipe) : Outcome i a r :=
  match prepare i a r with
  | .error f => .rejected f
  | .ok g =>
      if h : g.check = true then .accepted g h
      else .residual g (Bool.eq_false_iff.mpr h)

def Outcome.certificate {k : Nat} {i : Input k} {a : Site} {r : Recipe} :
    Outcome i a r → Option (Σ p, Edit i a p)
  | .accepted g h => some ⟨g.replacement,g.finishChecked h⟩
  | _ => none

def Outcome.result {k : Nat} {i : Input k} {a : Site} {r : Recipe}
    (o : Outcome i a r) : Option (Input k) :=
  o.certificate.map (fun e => e.2.after)

def Outcome.generatedGoals {k : Nat} {i : Input k} {a : Site} {r : Recipe} :
    Outcome i a r → List Goal
  | .accepted g _ | .residual g _ => g.goals
  | .rejected _ => []

def Outcome.remainingGoals {k : Nat} {i : Input k} {a : Site} {r : Recipe} :
    Outcome i a r → List Goal
  | .residual g _ => g.remaining
  | _ => []

def Outcome.failure {k : Nat} {i : Input k} {a : Site} {r : Recipe} :
    Outcome i a r → Option Failure
  | .rejected f => some f
  | _ => none

/-- Original theorem-shaped conclusion: no manually supplied outer
inference equality, addressed subtree lookup, or guarded goal. -/
theorem Generated.preserves {k : Nat} {i : Input k} {a : Site} {r : Recipe}
    (g : Generated i a r) (ok : g.check = true) :
    let e := g.finishChecked ok
    e.after.root.context = i.root.context ∧ e.after.sequent = i.sequent ∧
      e.after.goal = i.goal ∧
      lookupScope e.after.root a = some (g.localCtx,g.replacement) :=
  ⟨(g.finishChecked ok).sameContext,(g.finishChecked ok).sameSequent,
    (g.finishChecked ok).sameGoal,(g.finishChecked ok).afterLookup⟩

#print axioms Generated.finish
#print axioms Generated.exactIssue
#print axioms Generated.preserves
end GuardedSequentEditor.Automation
