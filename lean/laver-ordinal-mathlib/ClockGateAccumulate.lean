import ClockGateLoop
set_option autoImplicit false
namespace NativeQuery.ClockGatePaths
open Aperture.Graded Aperture.Tree Ordinal
open NativeQuery.ClockFiniteLower NativeQuery.TreeOrdinalInterpretation
noncomputable section

def accumStep (t p n : Nat) (l : List V) (y : V) : V :=
  afterReturns (stepGuardList t)
    (gateBox (t+4) p (args (stepGuardList t) y::replyBox t n::l))

def accumulate (t p n : Nat) (l : List V) : Nat → V → V
 | 0,y => y
 | m+1,y => accumulate t p n l m (accumStep t p n l y)

theorem loopStep (g t p n m : Nat) (l : List V) (y : V) (k : List I)
    (b : Nat) (hb : l[b]? = some (basal (t+4))) :
    Path g (t+4) (.run y (.loop (m+1) (savedStep t p n l)::k))
      (.run (accumStep t p n l y) (.loop m (savedStep t p n l)::k)) := by
  take_step 0
  clear_step
  change Path g (t+4) (.run y (.call (wrap (t+4) (savedStep t p n l))::.loop m (savedStep t p n l)::k)) _
  rw [savedStepCall]
  refine (guardPeel g (t+4) (stepGuardList t) _ _ _ (stepPositive t)).trans ?_
  take_step 0
  change Path g (t+4) (.run (args (stepGuardList t) y)
    (.build (p+2) (args (stepGuardList t) y::replyBox t n::l)::returns (stepGuardList t) (.loop m (savedStep t p n l)::k))) _
  have hget : (args (stepGuardList t) y::replyBox t n::l)[b+2]? = some (basal (t+4)) := hb
  have hlt : b<l.length := List.getElem?_eq_some_iff.mp hb |>.choose
  refine (gateBuild g t p _ _ (b+2) hget (by simp; omega) _).trans ?_
  exact guardReturn g (t+4) (stepGuardList t) _ _

theorem loopRun (g t p n m : Nat) (l : List V) (y : V) (k : List I)
    (b : Nat) (hb : l[b]? = some (basal (t+4))) :
    Path g (t+4) (.run y (.loop m (savedStep t p n l)::k))
      (.run (accumulate t p n l m y) k) := by
  induction m generalizing y with
  | zero => exact Path.next 0 (.inr rfl) (.refl _)
  | succ m ih => exact (loopStep g t p n m l y k b hb).trans (ih _)

theorem atomGate (t p : Nat) (l : List V) :
    atom (gateBox (t+4) p l)=some (0,0,.gate (gateF (t+4) p l)) := by
  unfold gateBox
  rw [atomIdGuard,atomIdGuard]
  change atom (idGuard (t+4) false (.tag 0 0 (.gate (gateF (t+4) p l))))=_
  rw [atomIdGuard]
  rfl

theorem atomAccum (t p n : Nat) (l : List V) (y : V) :
    atom (accumStep t p n l y)=atom (gateBox (t+4) p (args (stepGuardList t) y::replyBox t n::l)) :=
  atomAfterReturns _ _

theorem gateEnterTail (g t p n : Nat) (l : List V) (x : V) (k : List I) :
    Path g (t+4) (step (clock g (t+4)) x k n (.ask (gateF (t+4) p l)))
      (.run (replyBox t n) (.build p (replyBox t n::l)::gateReturn t++(.observe::k))) := by
  clear_step
  take_step 0
  clear_step
  take_step 0
  clear_step
  take_step 0
  clear_step
  take_step 0
  clear_step
  take_step 0
  clear_step
  exact Path.refl _

def gateReturns (t : Nat) (x : V) : V :=
  idGuard (t+3) false (idGuard (t+2) true (idGuard (t+2) true (idGuard (t+3) false x)))

theorem finishGate (g t : Nat) (x : V) (k : List I) :
    Path g (t+4) (.run x (gateReturn t++k)) (.run (gateReturns t x) k) := by
  unfold gateReturn
  exact Path.next 0 (.inr rfl) (Path.next 0 (.inr rfl)
    (Path.next 0 (.inr rfl) (Path.next 0 (.inr rfl) (.refl _))))

theorem gateReturnsAtom (t : Nat) (x : V) : atom (gateReturns t x)=atom x := by
  unfold gateReturns
  rw [atomIdGuard,atomIdGuard,atomIdGuard,atomIdGuard]

theorem gateBasePick (g t p n : Nat) (x a : V) (l : List V) (k : List I) :
    Path g (t+4) (.run x (.build p (replyBox t n::a::l)::gateReturn t++k))
      (.run (gateReturns t a) k) := by
  have hp : 1 % (replyBox t n::a::l).length = 1 := Nat.mod_eq_of_lt (by simp)
  cases p with
  | zero =>
    take_step 1
    simp [step,clock,pick]
    exact finishGate g t a k
  | succ p =>
    take_step 5
    simp [step,clock,pick]
    exact finishGate g t a k

-- Observation is private; the following ask completely overwrites the current value.
def ObsAcc (g d : Nat) (x : V) := Acc (Edge (clock g d)) (.run x [.observe])
def ObsRank (g d : Nat) (x : V) (h : ObsAcc g d x) : Ordinal.{0} :=
  stateRank g d false (.run x [.observe]) h

theorem askAcc (g d : Nat) (x y f : V) (k : List I)
    (h : Acc (Edge (clock g d)) (.run x (.ask f::k))) :
    Acc (Edge (clock g d)) (.run y (.ask f::k)) := by
  constructor
  intro z hz
  cases hz with
  | move _ _ _ a => exact h.inv (.move x k (.ask f) a)

theorem askRankEq (g d : Nat) (x y f : V) (k : List I)
    (h : Acc (Edge (clock g d)) (.run x (.ask f::k)))
    (h' : Acc (Edge (clock g d)) (.run y (.ask f::k))) :
    stateRank g d false _ h = stateRank g d false _ h' := by
  unfold stateRank
  rw [unfoldBranch _ _ _ _ h, unfoldBranch _ _ _ _ h']
  rfl

def obsState (x : V) : Option (Nat × Nat × V) → S
  | some (0,0,.endMark) => .run x []
  | some (0,0,.gate f) => .run x [.ask f]
  | _ => .blocked

theorem obsStep (g d a : Nat) (x : V) :
    step (clock g d) x [] a .observe = obsState x (atom x) := by
  simp only [step,clock,obsState,show atom (wrap d x)=atom x from atomIdGuard d false x]
  cases atom x with
  | none => rfl
  | some z =>
    obtain ⟨c,i,u⟩ := z
    cases c <;> cases i <;> cases u <;> rfl

theorem obsStateAcc (g d : Nat) (x y : V) (v : Option (Nat × Nat × V))
    (h : Acc (Edge (clock g d)) (obsState x v)) :
    Acc (Edge (clock g d)) (obsState y v) := by
  cases v with
  | none => exact h
  | some z =>
    obtain ⟨c,i,u⟩ := z
    cases c <;> cases i <;> try exact h
    cases u <;> try exact h
    · constructor; intro _ he; cases he
    · exact askAcc g d _ _ _ [] h

theorem obsAccEq (g d : Nat) (x y : V) (he : atom x = atom y)
    (h : ObsAcc g d x) : ObsAcc g d y := by
  constructor
  intro z hz
  cases hz with
  | move _ _ _ a =>
    rw [obsStep,←he]
    exact obsStateAcc g d x y (atom x) ((obsStep g d a x) ▸ h.inv (.move x [] .observe a))

theorem stateRankCongr (g d : Nat) (full : Bool) (s t : S) (e : s=t)
    (hs : Acc (Edge (clock g d)) s) (ht : Acc (Edge (clock g d)) t) :
    stateRank g d full s hs = stateRank g d full t ht := by subst t; rfl

theorem doneRank (g d : Nat) (x : V)
    (h : Acc (Edge (clock g d)) (.run x [])) :
    stateRank g d false _ h = 0 := by cases h; rfl

theorem obsStateRankEq (g d : Nat) (x y : V) (v : Option (Nat × Nat × V))
    (h : Acc (Edge (clock g d)) (obsState x v))
    (h' : Acc (Edge (clock g d)) (obsState y v)) :
    stateRank g d false _ h = stateRank g d false _ h' := by
  cases v with
  | none => rfl
  | some z =>
    obtain ⟨c,i,u⟩ := z
    cases c <;> cases i <;> try rfl
    cases u <;> try rfl
    · exact (doneRank g d x h).trans (doneRank g d y h').symm
    · exact askRankEq g d x y _ [] h h'

theorem obsRankEq (g d : Nat) (x y : V) (he : atom x = atom y)
    (h : ObsAcc g d x) (h' : ObsAcc g d y) :
    ObsRank g d x h = ObsRank g d y h' := by
  unfold ObsRank stateRank
  rw [unfoldBranch _ _ _ _ h,unfoldBranch _ _ _ _ h']
  change stateRank g d false _ (h.inv (.move x [] .observe 0)) =
    stateRank g d false _ (h'.inv (.move y [] .observe 0))
  have hx := obsStep g d 0 x
  have hy : step (clock g d) y [] 0 .observe = obsState y (atom x) :=
    (obsStep g d 0 y).trans (congrArg (obsState y) he.symm)
  let ax := hx ▸ h.inv (.move x [] .observe 0)
  let ay := hy ▸ h'.inv (.move y [] .observe 0)
  exact (stateRankCongr g d false _ _ hx _ ax).trans
    ((obsStateRankEq g d x y (atom x) ax ay).trans (stateRankCongr g d false _ _ hy _ ay).symm)

#print axioms loopRun
#print axioms obsRankEq
end
end NativeQuery.ClockGatePaths
