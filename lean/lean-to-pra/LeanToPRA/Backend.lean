import LeanToCalculus.Engine
import LeanToCalculus.Representation
import LeanToPRA.Quote

set_option autoImplicit false
namespace LeanToPRA
open Lean Elab Command

/-- Backend-neutral engine invokes this concrete elaborator. The produced
declaration contains both the literal formula and a checked derivation. -/
def praBackend : LeanToCalculus.Backend where
  name := `PRA
  compile source := do
    let target := source.appendAfter "_pra"
    let name := mkIdent ((Name.str .anonymous "_root_") ++ target)
    let source := mkIdent source
    elabCommand (← `(def $name : Compiled := pra_quote @$source))
    if (← get).messages.hasErrors then
      throwError "PRA compilation of {source} failed; no artifact cached"
    let axioms ← Lean.collectAxioms target
    unless axioms.all (fun a => [`propext,`Classical.choice,`Quot.sound].contains a) do
      throwError "PRA artifact {target} depends on unsupported axioms {axioms}"
    return target

/-- Compile the named theorem and its tagged dependency graph, caching
actual checked artifacts. Untagged dependencies are not claimed compiled:
in this model-uniform backend their use is justified by the kernel proof
of the all-model statement, not by a proof-code translation. -/
elab "pra_compile " source:ident : command => do
  let decl ← resolveGlobalConstNoOverload source
  let (entries, p) ← LeanToCalculus.run praBackend decl
  for e in entries do
    logInfo m!"PRA: {e.source} → {e.target}"
  logInfo m!"Selected source declarations: {p.order.size}; unselected immediate dependency frontier: {p.frontier.size}"

/-- Inspect actual checked artifacts without claiming a rule count for
an opaque completeness proof or unfolding the embedded PR programs. -/
def inspectArtifact (backend decl : Name) : CommandElabM Unit := do
  let env ← getEnv
  let some a := LeanToCalculus.cached env backend decl |
    throwError "No compiled PRA artifact for {decl}; run pra_compile first"
  let p := LeanToCalculus.plan env decl
  let formula ← liftTermElabM do
    let e ← Meta.mkAppM ``Compiled.formula #[mkConst a.target]
    Meta.ppExpr (← Meta.whnf e)
  logInfo m!"Backend: {backend} (literal Object.Derives); artifact: {a.target}"
  logInfo m!"Formula: {formula}"
  logInfo m!"Selected dependencies: {p.order}"
  logInfo m!"Unselected frontier: {p.frontier}"
  logInfo m!"Axioms: {← Lean.collectAxioms a.target}"

elab "pra_inspect " source:ident : command => do
  inspectArtifact `PRA (←resolveGlobalConstNoOverload source)

end LeanToPRA
