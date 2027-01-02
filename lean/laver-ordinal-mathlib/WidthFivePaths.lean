import ClockWideLower
set_option autoImplicit false
set_option warningAsError true
namespace NativeQuery.ClockGatePaths
open Aperture.Graded Aperture.Tree Ordinal
open NativeQuery.ClockFiniteLower NativeQuery.TreeOrdinalInterpretation

/-- Exact original loop setup selecting an executable captured box as its
step (as opposed to constructing the fixed width-four step closure). -/
theorem pickedLoopSetup (g t n : Nat) (x a f : V) (l : List V) (k : List I) :
    Path g (t+4) (.run x (.build 2 (replyBox t n::a::f::l)::k))
      (.run (args (iterGuardList t) a)
        (.loop n (args (numeralGuards t) f)::returns (iterGuardList t) k)) := by
  take_step 2
  clear_step
  take_step 2
  clear_step
  take_step 0
  simp only [step,clock,pick,List.getElem?_cons_zero,Nat.zero_mod]
  take_step 0
  clear_step
  take_step 2
  simp [step,clock,pick]
  change Path g (t+4) (.run f (.call (wrap (t+4) (replyBox t n))::.second 1 (replyBox t n::a::f::l)::k)) _
  rw [numeralCall]
  refine (guardPeel g (t+4) (numeralGuards t) _ _ _ (numeralPositive t)).trans ?_
  take_step 0
  change Path g (t+4) (.run (wrap (t+4) (.iter n (args (numeralGuards t) f)))
      (returns (numeralGuards t) (.second 1 (replyBox t n::a::f::l)::k))) _
  refine (guardReturn g (t+4) (numeralGuards t) _ _).trans ?_
  take_step 0
  clear_step
  take_step 5
  simp only [step,clock,pick]
  simp
  change Path g (t+4) (.run a (.call (wrap (t+4) (afterReturns (numeralGuards t)
      (wrap (t+4) (.iter n (args (numeralGuards t) f)))))::k)) _
  change Path g (t+4) (.run a (.call (guards (iterGuardList t) (.iter n (args (numeralGuards t) f)))::k)) _
  refine (guardPeel g (t+4) (iterGuardList t) _ _ _ (iterPositive t)).trans ?_
  exact Path.next 0 (.inr rfl) (.refl _)

/-- The step of the outer loop makes an actual executable closure of
fuel four, retaining the previous accumulator in its pool. Width five
makes all new argument and return guards positive. -/
def higherStep (n : Nat) (a : V) (l : List V) (y : V) : V :=
  afterReturns (stepGuardList 1)
    (wrap 5 (.clos 4 (args (stepGuardList 1) y::replyBox 1 n::a::l)))

theorem higherLoopStep (n m : Nat) (a : V) (l : List V) (y : V) (k : List I) :
    Path 0 5 (.run y (.loop (m+1) (savedStep 1 3 n (a::l))::k))
      (.run (higherStep n a l y) (.loop m (savedStep 1 3 n (a::l))::k)) := by
  take_step 0
  clear_step
  change Path 0 5 (.run y (.call (wrap 5 (savedStep 1 3 n (a::l)))::.loop m (savedStep 1 3 n (a::l))::k)) _
  rw [savedStepCall]
  refine (guardPeel 0 5 (stepGuardList 1) _ _ _ (stepPositive 1)).trans ?_
  take_step 0
  change Path 0 5 (.run (args (stepGuardList 1) y)
    (.build 5 (args (stepGuardList 1) y::replyBox 1 n::a::l)::returns (stepGuardList 1) (.loop m (savedStep 1 3 n (a::l))::k))) _
  take_step 1
  change Path 0 5 (.run (wrap 5 (.clos 4 (args (stepGuardList 1) y::replyBox 1 n::a::l)))
    (returns (stepGuardList 1) (.loop m (savedStep 1 3 n (a::l))::k))) _
  exact guardReturn 0 5 (stepGuardList 1) _ _

def higherAcc (n : Nat) (a:V) (l:List V) : Nat→V→V
  | 0,y=>y
  | m+1,y=>higherAcc n a l m (higherStep n a l y)

theorem higherLoopRun (n m:Nat)(a:V)(l:List V)(y:V)(k:List I):
    Path 0 5 (.run y (.loop m (savedStep 1 3 n (a::l))::k))
      (.run (higherAcc n a l m y) k):=by
  induction m generalizing y with
  | zero=>exact Path.next 0 (.inr rfl) (.refl _)
  | succ m ih=>exact (higherLoopStep n m a l y k).trans (ih _)

#print axioms pickedLoopSetup
#print axioms higherLoopStep
#print axioms higherLoopRun
end NativeQuery.ClockGatePaths
