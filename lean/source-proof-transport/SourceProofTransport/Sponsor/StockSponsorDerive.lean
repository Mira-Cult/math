import Lean.Elab.Tactic.Basic
import Lean.Meta.Tactic.Apply
import Lean.Meta.Tactic.Assumption
import SourceProofTransport.Sponsor.StockSponsorPacking
/-!
**Search terms** · constructor proof generator | primitive recursive composition |
static source compiler | syntax directed tactic

Close Rep goals by ordinary application of constructor lemmas. The name
convention for e.g. RichGentzen.Tree.andF is Rep.Tree_andF. All proof
and program terms are checked by Lean. The tactic never evaluates input
data or registers any kernel declarations.
-/

set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.Static.Derive
open Lean Meta Elab Tactic

private def lookup (n : Name) : Name :=
  match n with
  | ``List.nil => ``Rep.nil
  | ``List.cons => ``Rep.cons
  | ``List.length => ``Rep.length
  | ``Prod.mk => ``Rep.pair
  | ``Prod.fst => ``Rep.first
  | ``Prod.snd => ``Rep.second
  | ``Option.none => ``Rep.none
  | ``Option.some => ``Rep.some
  | ``HAdd.hAdd | ``Nat.add => ``Rep.sum
  | ``HSub.hSub | ``Nat.sub => ``Rep.diff
  | `Z3Source.SortTy.nat => ``Rep |>.str "sortNat"
  | `Z3Source.SortTy.set => ``Rep |>.str "sortSet"
  | `Z3Source.SortTy.level => ``Rep |>.str "level"
  | .str (.str _ base) field => .str ``Rep (base ++ "_" ++ field)
  | _ => .str ``Rep n.toString

private def expand (g : MVarId) : MetaM (List MVarId) := g.withContext do
  let t ← instantiateMVars (← g.getType)
  unless t.isAppOfArity ``Rep 5 do
    g.assumption
    return []
  try
    withReducible g.assumption
    return []
  catch _ => pure ()
  let f := t.appArg!
  let body := ((mkApp f (.bvar 0)).headBeta).consumeMData
  if let some k := body.nat? then
    let pr ← mkAppOptM ``Rep.K #[t.getAppArgs[0]!,t.getAppArgs[1]!,some (mkNatLit k)]
    g.assign pr
    return []
  if let .const name _ := body.getAppFn then
    if name == ``OfNat.ofNat then
      return ← g.applyConst ``Rep.K
    let lemmaName := lookup name
    if (← getEnv).contains lemmaName then
      return ← g.applyConst lemmaName
  try g.assumption; return []
  catch _ => throwError "No numerical constructor or input for {f} (head {body.getAppFn})"

elab "assemble_words" : tactic => do
  let mut todo := [← getMainGoal]
  while let g::gs := todo do
    if ← g.isAssigned then todo := gs
    else todo := (← expand g) ++ gs
  replaceMainGoal []

end StockSponsor.Static.Derive
