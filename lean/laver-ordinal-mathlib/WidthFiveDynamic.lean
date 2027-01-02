import WidthFiveOperator
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
namespace NativeQuery.ClockGatePaths
open Aperture.Graded Aperture.Tree Ordinal
open NativeQuery.ClockFiniteLower NativeQuery.TreeOrdinalInterpretation
noncomputable section

theorem higherStepAdds (n j:Nat)(f0:V)(l:List V)(y:V)(i:Nat)
    (hb:l[i]?=some (basal 5))(h:Adds (omega0^(j:Ordinal.{0})) y):
    Adds (omega0^((j+1:Nat):Ordinal.{0})) (higherStep n f0 l y):=by
  exact addsReturns _ stepTwo (addsWrap (addsSuccessorClosure j _ (replyBox 1 n::f0::l) (i+2) hb
    (addsArgs _ stepTwo h)))

theorem higherAccAdds (n m j:Nat)(f0:V)(l:List V)(y:V)(i:Nat)
    (hb:l[i]?=some (basal 5))(h:Adds (omega0^(j:Ordinal.{0})) y):
    Adds (omega0^((j+m:Nat):Ordinal.{0})) (higherAcc n f0 l m y):=by
  induction m generalizing y j with
  | zero=>simpa [higherAcc] using h
  | succ m ih=>
    change Adds (omega0^((j+(m+1):Nat):Ordinal.{0})) (higherAcc n f0 l m (higherStep n f0 l y))
    have q:=ih (j+1) _ (higherStepAdds n j f0 l y i hb h)
    rw [show j+(m+1)=j+1+m by omega]
    exact q

def dynamicF (n:Nat)(f0:V)(l:List V):V:=
  afterReturns (iterGuardList 1) (higherAcc n f0 l n (args (iterGuardList 1) f0))

theorem dynamicFAdds (n:Nat)(f0:V)(l:List V)(i:Nat)(hb:l[i]?=some (basal 5))
    (h:Adds (1:Ordinal.{0}) f0): Adds (omega0^(n:Ordinal.{0})) (dynamicF n f0 l):=by
  have h0:Adds (omega0^(0:Ordinal.{0})) f0:=by simpa using h
  have z:=higherAccAdds n n 0 f0 l (args (iterGuardList 1) f0) i hb (addsArgs _ iterTwo h0)
  simpa [dynamicF] using addsReturns _ iterTwo z

/-- At a *fixed* gate body of fuel nine, the numerical reply builds an
operator of arbitrarily high finite exponent, then calls that operator.
The explicit first feed is an ordinary original build, not a script.
-/
theorem dynamicGatePath (n:Nat)(f0 a:V)(l:List V)(y:V)
    (hy:Path 0 5 (.run a (.call (wrap 5 (dynamicF n f0 (a::l)))::gateReturn 1++[.observe]))
                 (.run y (gateReturn 1++[.observe]))) :
    Path 0 5 (step (clock 0 5) (gateBox 5 9 (f0::a::l)) [] n (.ask (gateF 5 9 (f0::a::l))))
      (.run (gateReturns 1 y) [.observe]):=by
  refine (gateEnterTail 0 1 9 n (f0::a::l) _ []).trans ?_
  take_step 2
  change Path 0 5 (.run (replyBox 1 n) (.build 8 (replyBox 1 n::f0::a::l)::
    .second 8 (replyBox 1 n::f0::a::l)::gateReturn 1++[.observe])) _
  refine (loopSetup 0 1 3 n _ f0 (a::l) (.second 8 (replyBox 1 n::f0::a::l)::gateReturn 1++[.observe])).trans ?_
  refine (higherLoopRun n n f0 (a::l) _ _).trans ?_
  refine (guardReturn 0 5 (iterGuardList 1) _ _).trans ?_
  take_step 0
  change Path 0 5 (.run (dynamicF n f0 (a::l)) (.build 8 (replyBox 1 n::f0::a::l)::
    .call (wrap 5 (dynamicF n f0 (a::l)))::gateReturn 1++[.observe])) _
  take_step 10
  simp only [step,clock,pick]
  simp
  exact hy.trans (finishGate 0 1 y [.observe])

theorem dynamicGateLower (f0 a:V)(l:List V)(i:Nat)(hb:(a::l)[i]?=some (basal 5))
    (h0:Adds (1:Ordinal.{0}) f0)(ha:ObsAcc 0 5 a)
    (hx:ObsAcc 0 5 (gateBox 5 9 (f0::a::l))):
    ObsRank 0 5 a ha+omega0^omega0 ≤ ObsRank 0 5 (gateBox 5 9 (f0::a::l)) hx:=by
  have cofinal: (⨆ n:Nat,omega0^(n:Ordinal.{0}))=omega0^omega0:=by
    apply le_antisymm
    · apply Ordinal.iSup_le
      intro n
      exact Ordinal.opow_le_opow_right omega0_pos (Ordinal.natCast_lt_omega0 n).le
    · apply (Ordinal.opow_le_of_isSuccLimit omega0_ne_zero isSuccLimit_omega0).mpr
      intro b hb
      obtain ⟨n,rfl⟩:=Ordinal.lt_omega0.mp hb
      exact Ordinal.le_iSup _ n
  rw [←cofinal,Ordinal.add_iSup]
  apply Ordinal.iSup_le
  intro n
  have hf:=dynamicFAdds n f0 (a::l) i hb h0
  obtain ⟨y,hy,hyr⟩:=addsWrap hf a (gateReturn 1++[.observe])
  obtain ⟨hout,hr⟩:=gateReplyBound 0 1 9 n (f0::a::l) (gateReturns 1 y) hx
    (dynamicGatePath n f0 a l y hy)
  let hy':=obsAccEq 0 5 _ _ (gateReturnsAtom 1 y) hout
  obtain ⟨_,h⟩:=hyr hy'
  rw [←obsRankEq 0 5 _ _ (gateReturnsAtom 1 y) hout hy'] at h
  exact h.trans (le_self_add.trans hr)

/-- Launch 13: create a closure of fuel eleven (the base operator) and
pass it to the first closure, which creates the dynamic gate. -/
def installedF0 : V:=idGuard 4 true (idGuard 4 true (wrap 5 (.clos 11 [basal 5])))
def installedGate : V:=idGuard 4 false (idGuard 4 false (gateBox 5 9 [installedF0,basal 5]))

theorem installedF0Adds : Adds (1:Ordinal.{0}) installedF0:=
  addsGuard (addsGuard (addsWrap (addsBaseClosure 9 [basal 5] 0 rfl)) 4 true (by decide)) 4 true (by decide)

theorem installedGatePath : Path 0 5 (step (clock 0 5) .dot [] 13 .launch) (.run installedGate [.observe]) := by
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
  change Path 0 5 (.run installedF0 (.build 11 [installedF0,basal 5]::
    idReturn 4 false::idReturn 4 false::[.observe])) _
  refine (gateBuild 0 1 9 installedF0 [installedF0,basal 5] 1 rfl (by decide) _).trans ?_
  exact .next 0 (.inr rfl) (.next 0 (.inr rfl) (.refl _))

theorem basalObsAcc : ObsAcc 0 5 (basal 5):=by
  apply accessible
  apply Stops.next
  intro n
  exact Stops.done _

theorem widthFivePromptStrict : omega0^omega0+1 ≤ rank (cap 0 5 false):=by
  let h := accessible (clockStops 0 5)
  let hs := h.inv (.move .dot [] .launch 13)
  let hgate := installedGatePath.accessible hs
  have eq:atom installedGate=atom (gateBox 5 9 [installedF0,basal 5]):=by
    unfold installedGate
    rw [atomIdGuard,atomIdGuard]
  let hg:=obsAccEq 0 5 _ _ eq hgate
  have bound:=dynamicGateLower installedF0 (basal 5) [] 0 rfl installedF0Adds basalObsAcc hg
  have hl:omega0^omega0≤ObsRank 0 5 installedGate hgate:=by
    rw [obsRankEq 0 5 _ _ eq hgate hg]
    exact le_add_self.trans bound
  have hy:omega0^omega0≤stateRank 0 5 false _ hs:=hl.trans (installedGatePath.rank_le hs false)
  exact (add_le_add hy le_rfl).trans (promptStep 0 5 false .dot [] .launch 13 h rfl)

theorem widthFiveFullStrict : omega0^omega0+1 ≤ rank (cap 0 5 true):=
  widthFivePromptStrict.trans (promptLeFull 0 5 start (accessible (clockStops 0 5)))

#print axioms higherStepAdds
#print axioms dynamicGateLower
#print axioms installedGatePath
#print axioms widthFivePromptStrict
#print axioms widthFiveFullStrict
end
end NativeQuery.ClockGatePaths
