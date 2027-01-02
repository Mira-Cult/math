import WidthFiveAmplify
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
namespace NativeQuery.ClockGatePaths
open Aperture.Graded Aperture.Tree Ordinal
open NativeQuery.ClockFiniteLower NativeQuery.TreeOrdinalInterpretation
noncomputable section

def amplifiedF0 : V:=swapArg (wrap 5 (.clos 15 [basal 5]))
def amplifiedF : V:=swapArg (wrap 5 (.clos 13 [amplifiedF0,basal 5]))
def amplifiedGate : V:=swapRet (swapRet (gateBox 5 11 [amplifiedF,amplifiedF0,basal 5]))

theorem amplifiedF0Adds : Adds (1:Ordinal.{0}) amplifiedF0:=
  addsGuard (addsGuard (addsWrap (addsBaseClosure 13 [basal 5] 0 rfl)) 4 true (by decide)) 4 true (by decide)

theorem amplifiedFAdds : Adds (omega0^omega0) amplifiedF:=
  addsGuard (addsGuard (addsWrap (addsOmegaClosure amplifiedF0 [basal 5] 0 rfl amplifiedF0Adds))
    4 true (by decide)) 4 true (by decide)

theorem amplifiedGatePath : Path 0 5 (step (clock 0 5) .dot [] 17 .launch) (.run amplifiedGate [.observe]):=by
  take_step 2
  clear_step
  take_step 1
  clear_step
  take_step 0
  clear_step
  take_step 1
  clear_step
  take_step 0
  clear_step
  take_step 0
  clear_step
  take_step 0
  change Path 0 5 (.run amplifiedF0 (.build 15 [amplifiedF0,basal 5]::
    idReturn 4 false::idReturn 4 false::[.observe])) _
  take_step 2
  clear_step
  take_step 1
  clear_step
  take_step 0
  clear_step
  take_step 1
  clear_step
  take_step 0
  clear_step
  take_step 0
  clear_step
  take_step 0
  change Path 0 5 (.run amplifiedF (.build 13 [amplifiedF,amplifiedF0,basal 5]::
    idReturn 4 false::idReturn 4 false::idReturn 4 false::idReturn 4 false::[.observe])) _
  refine (gateBuild 0 1 11 amplifiedF [amplifiedF,amplifiedF0,basal 5] 2 rfl (by decide) _).trans ?_
  exact .next 0 (.inr rfl) (.next 0 (.inr rfl) (.next 0 (.inr rfl) (.next 0 (.inr rfl) (.refl _))))

theorem widthFiveAmplifiedPrompt : omega0^(omega0+1)+1≤rank (cap 0 5 false):=by
  let h := accessible (clockStops 0 5)
  let hs:=h.inv (.move .dot [] .launch 17)
  let hg:=amplifiedGatePath.accessible hs
  have eq:atom amplifiedGate=atom (gateBox 5 11 [amplifiedF,amplifiedF0,basal 5]):=by
    unfold amplifiedGate swapRet
    rw [atomIdGuard,atomIdGuard,atomIdGuard,atomIdGuard]
  let hx:=obsAccEq 0 5 _ _ eq hg
  obtain ⟨ha,bnd⟩:=generalGateMultiplier 9 2 0 (basal 5) amplifiedF [amplifiedF,amplifiedF0,basal 5]
    rfl rfl (omega0^omega0) amplifiedFAdds hx
  have hl:omega0^(omega0+1)≤ObsRank 0 5 amplifiedGate hg:=by
    rw [obsRankEq 0 5 _ _ eq hg hx,Ordinal.opow_add_one]
    exact le_add_self.trans bnd
  have hy:omega0^(omega0+1)≤stateRank 0 5 false _ hs:=hl.trans (amplifiedGatePath.rank_le hs false)
  exact (add_le_add hy le_rfl).trans (promptStep 0 5 false .dot [] .launch 17 h rfl)

theorem widthFiveAmplifiedFull : omega0^(omega0+1)+1≤rank (cap 0 5 true):=
  widthFiveAmplifiedPrompt.trans (promptLeFull 0 5 start (accessible (clockStops 0 5)))

#print axioms amplifiedGatePath
#print axioms amplifiedFAdds
#print axioms widthFiveAmplifiedPrompt
#print axioms widthFiveAmplifiedFull
end
end NativeQuery.ClockGatePaths
