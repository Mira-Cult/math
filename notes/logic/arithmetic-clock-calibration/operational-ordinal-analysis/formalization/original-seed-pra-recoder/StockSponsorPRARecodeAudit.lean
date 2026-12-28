import StockSponsorPRARecodeFinal
import StockSponsorPRARecodeFibre
import StockSponsorPRARecodeLocation
import StockSponsorLiveWOMotorExact
import StockSponsorLiveWOMotorRank
import Lean.Elab.Command
import Lean.Util.FoldConsts

/-!
**Search terms** · calibrated PRA descent | formula regression | kernel dependencies |
consistency | graph well-foundedness | Motor rank

Opt-in checks outside the import closure of the proofs. The named exclusions
test for regressions through specific known results. They supplement the
mathematical review and the replay driver's axiom checks.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8000

namespace StockSponsor.PRA.Recode.Audit
open Aperture.PRA.Object (Derives Tm Fm)
open StockSponsorOriginalRawProof (provesPR)
open StockSponsorSeedDomain (certifiedPR)

private def expected : Fm :=
  let p := Tm.var 0
  let n := Tm.var 1
  let yes (v : Tm) := Fm.eq v (.succ .zero)
  let m (i : Tm) := Tm.one image (.two certifiedPR p i)
  Fm.imp (yes (.one provesPR p)) (yes (.two Aperture.Graded.Wide.literal (m n.succ) (m n)))

example : Derives (fun _ => False) [] expected := descent

#check @StockSponsor.PRA.Recode.descent
#check @StockSponsor.PRA.Recode.fibreOrder
#check @StockSponsor.PRA.Recode.locationNat
#print axioms StockSponsor.PRA.Recode.descent
#print axioms StockSponsor.PRA.Recode.preserves

open Lean

/-- Follow the checked declarations, including imported proof bodies.
The recursion uses a visited set for inductives and their constructors. -/
private partial def visit (env : Environment) (c : Name) : StateM NameSet Unit := do
  if (← getThe NameSet).contains c then return
  modify fun ns => ns.insert c
  let deps (e : Expr) := e.getUsedConstants.forM (visit env)
  match env.checked.get.find? c with
  | some (.defnInfo v) => deps v.type *> deps v.value
  | some (.thmInfo v) => deps v.type *> deps v.value
  | some (.opaqueInfo v) => deps v.type *> deps v.value
  | some (.inductInfo v) => deps v.type *> v.ctors.forM (visit env)
  | some v => deps v.type
  | none => pure ()

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  for root in [``descent, ``preserves] do
    let seen := ((visit env root).run {}).2
    for name in seen.toList do
      unless (env.checked.get.find? name).isSome do
        throwError "missing checked dependency {name}"
    let common := [``nativeAccept, ``Aperture.Graded.Wide.literal, ``provesPR,
      ``Aperture.PRA.Finite.Expr.Native.checkedMatrix]
    let specific := if root == ``descent then
        [``StockSponsor.PRA.Object.descent, ``certifiedPR, ``Aperture.PRA.Object.complete]
      else [``fibreOrder, ``branchValid, ``Motor.lowValid]
    for name in common ++ specific do
      unless seen.contains name do
        throwError "{root} lost dependency {name}"
    for name in [``StockSponsor.Number.consistent, ``StockSponsor.Number.initial_accessible,
        ``StockSponsorSeedDomain.well_founded, ``Aperture.Graded.clockStops,
        ``Aperture.Graded.capOmega, ``Aperture.Graded.Wide.literalOrder,
        ``Aperture.PRA.natModel, ``StockSponsor.Live.WOEditor.Fibres.Motor.effective,
        ``StockSponsor.Live.WOEditor.Fibres.Motor.measureLaunch] do
      if seen.contains name then
        throwError "{root} depends on {name}"
    logInfo m!"{root} passed dependency checks over {seen.toList.length} declarations"

end StockSponsor.PRA.Recode.Audit
