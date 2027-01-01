import Lean

/-! Theory-neutral source dependency discovery and checked artifact cache.
The backend, not this engine, decides how a Lean theorem is compiled.
Tags request compilation; tags alone never constitute target evidence. -/
set_option autoImplicit false
namespace LeanToCalculus
open Lean Elab Command

initialize sourceAttribute : TagAttribute ←
  registerTagAttribute `calculus_source "Mark an ordinary Lean declaration as a requested calculus-compilation dependency"

structure Artifact where
  source : Name
  backend : Name
  target : Name
  deriving Inhabited, Repr

initialize artifactCache : SimplePersistentEnvExtension Artifact (Array Artifact) ←
  registerSimplePersistentEnvExtension {
    name := `calculusArtifactCache
    addEntryFn := Array.push
    addImportedFn := fun entries => entries.foldl (fun acc xs => acc ++ xs) #[] }

def cached (env : Environment) (backend source : Name) : Option Artifact :=
  (artifactCache.getState env).find? fun a => a.backend == backend && a.source == source

/-- All constant dependencies of both type and body, including those used
in ordinary Lean proofs. The kernel's exact expression dependencies, not
textual identifier guesses. -/
def directDependencies (env : Environment) (decl : Name) : Array Name :=
  match env.find? decl with
  | none => #[]
  | some ci => ci.getUsedConstantsAsSet.toArray

structure Plan where
  order : Array Name
  frontier : Array Name
  deriving Inhabited, Repr

/-- Follow the requested subgraph transitively. The unselected frontier
is retained rather than described as compiled. An untagged explicit root
is also always compiled. -/
partial def plan (env : Environment) (root : Name)
    (select : Name → Bool := sourceAttribute.hasTag env) : Plan := Id.run do
  let rec visit (n : Name) (seen : NameSet) (p : Plan) : NameSet × Plan := Id.run do
    if seen.contains n then return (seen,p)
    let mut seen := seen.insert n
    let mut p := p
    for d in directDependencies env n do
      if select d then
        let (s,q) := visit d seen p
        seen := s; p := q
      else if !p.frontier.contains d then
        p := {p with frontier := p.frontier.push d}
    return (seen,{p with order := p.order.push n})
  return (visit root {} ⟨#[],#[]⟩).2

/-- A backend must construct a declaration and return its actual name.
Metadata are only recorded once the declaration exists. The backend
defines the type of its artifact, including the checked target judgment. -/
structure Backend where
  name : Name
  compile : Name → CommandElabM Name

/-- The selected dependency graph is compiled once per backend. Cache
entries are scoped by backend and immutable source declaration name.
An exception identifies the actual failed source and leaves no fake
artifact entry. The unselected frontier remains explicit. -/
def runWith (b : Backend) (root : Name)
    (select : Environment→Name→Bool) :
    CommandElabM (Array Artifact × Plan) := do
  unless (← getEnv).contains root do throwError "Unknown source declaration {root}"
  let env ← getEnv
  let p := plan env root (select env)
  let mut results := #[]
  for source in p.order do
    if let some a := cached (← getEnv) b.name source then
      unless (← getEnv).contains a.target do
        throwError "Missing cached artifact {a.target}"
      results := results.push a
    else
      let target ← b.compile source
      unless (← getEnv).contains target do
        throwError "Backend {b.name} did not produce a declaration for {source}"
      let a := ⟨source,b.name,target⟩
      modifyEnv (artifactCache.addEntry · a)
      results := results.push a
  return (results,p)

/-- Default dependency-tag behavior, kept as the original API. -/
def run (b : Backend) (root : Name) : CommandElabM (Array Artifact × Plan) :=
  runWith b root (fun env=>sourceAttribute.hasTag env)

end LeanToCalculus
