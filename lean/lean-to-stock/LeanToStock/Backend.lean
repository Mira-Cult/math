import LeanToStock.Transport
set_option autoImplicit false
namespace LeanToStock
open Lean Elab Command

/-- Reuse an already checked PRA backend artifact, preferring actual
constructive certificate data when available. The Stock proof-existence
output uses the existing literal graph and Hilbert transports. -/
elab "stock_from_pra " source:ident : command => do
  let decl ← resolveGlobalConstNoOverload source
  let env ← getEnv
  if let some a := LeanToCalculus.cached env `Stock.FromPRA decl then
    logInfo m!"Reused exact Stock artifact {a.target}"
  else
    let target := decl.appendAfter "_stock"
    let targetName := mkIdent ((Name.str .anonymous "_root_") ++ target)
    if let some a := LeanToCalculus.cached env `PRA.NatCertificate decl then
      let src:=mkIdent a.target
      elabCommand (← `(def $targetName : StockCompiled := fromCertificate $src))
    else
      let some a := (LeanToCalculus.cached env `PRA.NatProof decl).orElse
          (fun _=>LeanToCalculus.cached env `PRA decl) |
        throwError "No compiled PRA artifact for {decl}; compile the supported source theorem first"
      let src:=mkIdent a.target
      elabCommand (← `(def $targetName : StockCompiled := uptranslate $src))
    if (←get).messages.hasErrors then
      throwError "Stock proof transport failed to elaborate"
    let axioms ← Lean.collectAxioms target
    unless axioms.all (fun a=>[`propext,`Classical.choice,`Quot.sound].contains a) do
      throwError "Stock proof transport contains unsupported axioms {axioms}"
    modifyEnv (LeanToCalculus.artifactCache.addEntry · ⟨decl,`Stock.FromPRA,target⟩)
    logInfo m!"PRA artifact → actual Stock proof existence: {decl} → {target}"

end LeanToStock
