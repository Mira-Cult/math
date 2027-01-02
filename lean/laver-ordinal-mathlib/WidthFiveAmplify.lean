import WidthFiveDynamic
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
namespace NativeQuery.ClockGatePaths
open Aperture.Graded Aperture.Tree Ordinal
open NativeQuery.ClockFiniteLower NativeQuery.TreeOrdinalInterpretation
noncomputable section

theorem pickPath (g d p i:Nat)(x a:V)(L:List V)(hi:L[i]?=some a)(k:List I):
    Path g d (.run x (.build p L::k)) (.run a k):=by
  have hl:i<L.length:=(List.getElem?_eq_some_iff.mp hi).choose
  cases p with
  | zero=>
    take_step i
    simp [step,clock,pick,Nat.mod_eq_of_lt hl,hi]
    exact .refl _
  | succ p=>
    take_step (5*i)
    simp [step,clock,pick,Nat.mod_eq_of_lt hl,hi]
    exact .refl _

/-- Arbitrary pool indices and any fuel ≥2: the three leaves are
actual picks with the original clock's two digit conventions. -/
theorem generalPickedLoopSetup (g t n p ni ai fi:Nat)(x a f:V)(L:List V)
    (hn:L[ni]?=some (replyBox t n))(ha:L[ai]?=some a)(hf:L[fi]?=some f)(k:List I):
    Path g (t+4) (.run x (.build (p+2) L::k))
      (.run (args (iterGuardList t) a)
        (.loop n (args (numeralGuards t) f)::returns (iterGuardList t) k)):=by
  take_step 2
  clear_step
  take_step 2
  clear_step
  refine (pickPath g (t+4) p ni x _ L hn _).trans ?_
  take_step 0
  clear_step
  refine (pickPath g (t+4) p fi _ _ L hf _).trans ?_
  change Path g (t+4) (.run f (.call (wrap (t+4) (replyBox t n))::.second (p+1) L::k)) _
  rw [numeralCall]
  refine (guardPeel g (t+4) (numeralGuards t) _ _ _ (numeralPositive t)).trans ?_
  take_step 0
  change Path g (t+4) (.run (wrap (t+4) (.iter n (args (numeralGuards t) f)))
      (returns (numeralGuards t) (.second (p+1) L::k))) _
  refine (guardReturn g (t+4) (numeralGuards t) _ _).trans ?_
  take_step 0
  clear_step
  refine (pickPath g (t+4) (p+1) ai _ a L ha _).trans ?_
  change Path g (t+4) (.run a (.call (guards (iterGuardList t) (.iter n (args (numeralGuards t) f)))::k)) _
  refine (guardPeel g (t+4) (iterGuardList t) _ _ _ (iterPositive t)).trans ?_
  exact .next 0 (.inr rfl) (.refl _)

/-- Any captured element is observable after one real reply. -/
theorem gateCapturedAcc (p i:Nat)(a:V)(l:List V)(hl:l[i]?=some a)
    (hx:ObsAcc 0 5 (gateBox 5 p l)):ObsAcc 0 5 a:=by
  have path:= (gateEnterTail 0 1 p 0 l (gateBox 5 p l) []).trans
    ((pickPath 0 5 p (i+1) (replyBox 1 0) a (replyBox 1 0::l) hl (gateReturn 1++([.observe]:List I))).trans
      (finishGate 0 1 a [.observe]))
  obtain ⟨h,_⟩:=gateReplyBound 0 1 p 0 l (gateReturns 1 a) hx path
  exact obsAccEq 0 5 _ _ (gateReturnsAtom 1 a) h

theorem generalGateMultiplier (p ai fi:Nat)(a f:V)(L:List V)
    (ha:L[ai]?=some a)(hf:L[fi]?=some f)(β:Ordinal.{0})(h:Adds β f)
    (hx:ObsAcc 0 5 (gateBox 5 (p+2) L)):
    ∃ ha':ObsAcc 0 5 a,ObsRank 0 5 a ha'+β*omega0≤ObsRank 0 5 (gateBox 5 (p+2) L) hx:=by
  let hA:=gateCapturedAcc (p+2) ai a L ha hx
  refine ⟨hA,?_⟩
  rw [←Ordinal.iSup_mul_natCast,Ordinal.add_iSup]
  apply Ordinal.iSup_le
  intro n
  let z:=args (iterGuardList 1) a
  let w:=args (numeralGuards 1) f
  have hw:Adds β w:=addsArgs _ numeralTwo h
  obtain ⟨y,py,hy⟩:=addsLoop hw n z (returns (iterGuardList 1) (gateReturn 1++[.observe]))
  let out:=gateReturns 1 (afterReturns (iterGuardList 1) y)
  have hpath:Path 0 5 (step (clock 0 5) (gateBox 5 (p+2) L) [] n (.ask (gateF 5 (p+2) L))) (.run out [.observe]):=
    (gateEnterTail 0 1 (p+2) n L _ []).trans
      ((generalPickedLoopSetup 0 1 n p 0 (ai+1) (fi+1) _ a f (replyBox 1 n::L) rfl ha hf _).trans
        (py.trans ((guardReturn 0 5 (iterGuardList 1) y _).trans (finishGate 0 1 _ [.observe]))))
  obtain ⟨hout,hr⟩:=gateReplyBound 0 1 (p+2) n L out hx hpath
  have eq:atom out=atom y:=(gateReturnsAtom 1 _).trans (atomAfterReturns _ _)
  let hy':=obsAccEq 0 5 _ _ eq hout
  obtain ⟨hz,hzy⟩:=hy hy'
  rw [obsRankEq 0 5 _ _ (atomArgs _ _) hz hA,←obsRankEq 0 5 _ _ eq hout hy'] at hzy
  exact hzy.trans (le_self_add.trans hr)

/-- The `ω^ω` rank increment itself can be packaged as an executable
physical closure, by an actual argument swap using one Feed/Bind. -/
def swapArg (f:V):V:=idGuard 4 true (idGuard 4 true f)
def swapRet (x:V):V:=idGuard 4 false (idGuard 4 false x)

theorem addsOmegaClosure (f:V)(l:List V)(i:Nat)(hb:l[i]?=some (basal 5))
    (hf:Adds (1:Ordinal.{0}) f):Adds (omega0^omega0) (.clos 13 (f::l)):=by
  intro a k
  let f':=swapArg f
  let x:=gateBox 5 9 (f'::a::f::l)
  refine ⟨swapRet x,?_ ,?_⟩
  · take_step 0
    take_step 2
    clear_step
    take_step 1
    clear_step
    take_step 0
    clear_step
    take_step 5
    simp [step,clock,pick]
    take_step 0
    clear_step
    take_step 0
    clear_step
    take_step 0
    change Path 0 5 (.run f' (.build 11 (f'::a::f::l)::idReturn 4 false::idReturn 4 false::k)) _
    refine (gateBuild 0 1 9 f' (f'::a::f::l) (i+3) hb
      (by have hlt: i<l.length:=(List.getElem?_eq_some_iff.mp hb).choose; simp;omega) _).trans ?_
    exact .next 0 (.inr rfl) (.next 0 (.inr rfl) (.refl _))
  · intro hy
    have eq:atom (swapRet x)=atom x:=by unfold swapRet;rw [atomIdGuard,atomIdGuard]
    let hx:=obsAccEq 0 5 _ _ eq hy
    let ha:=gateCapturedAcc 9 1 a (f'::a::f::l) rfl hx
    have hf':Adds (1:Ordinal.{0}) f':=addsGuard (addsGuard hf 4 true (by decide)) 4 true (by decide)
    refine ⟨ha,?_⟩
    rw [obsRankEq 0 5 _ _ eq hy hx]
    exact dynamicGateLower f' a (f::l) (i+2) hb hf' ha hx

#print axioms generalPickedLoopSetup
#print axioms generalGateMultiplier
#print axioms addsOmegaClosure
end
end NativeQuery.ClockGatePaths
