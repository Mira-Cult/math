import ClockGatePaths
set_option autoImplicit false
namespace NativeQuery.ClockGatePaths
open Aperture.Graded Aperture.Tree Ordinal
open NativeQuery.ClockFiniteLower NativeQuery.TreeOrdinalInterpretation
abbrev Guard := Nat × Bool

def guards : List Guard → V → V
 | [], x => x
 | (h,r)::s,x => idGuard h r (guards s x)

def args (s : List Guard) (x : V) : V :=
  s.foldl (fun x (h,r) => idGuard (h-1) (!r) x) x
def returns (s : List Guard) (k : List I) : List I :=
  s.foldl (fun k (h,r) => idReturn (h-1) r :: k) k

def afterReturns (s : List Guard) (x : V) : V :=
  guards (s.map (fun (h,r) => (h-1,r))) x

theorem guardPeel (g d : Nat) (s : List Guard) (x f : V) (k : List I)
    (hp : ∀ a∈s, 0<a.1) :
    Path g d (.run x (.call (guards s f)::k))
      (.run (args s x) (.call f::returns s k)) := by
  induction s generalizing x k with
  | nil => exact .refl _
  | cons a s ih =>
    obtain ⟨h,r⟩ := a
    have hh := hp (h,r) List.mem_cons_self
    cases h with
    | zero => exact False.elim (Nat.not_lt_zero _ hh)
    | succ h =>
      refine Path.next 0 (.inr rfl) ?_
      exact ih _ _ (fun a ha => hp a (List.mem_cons_of_mem _ ha))

theorem guardReturn (g d : Nat) (s : List Guard) (x : V) (k : List I) :
    Path g d (.run x (returns s k)) (.run (afterReturns s x) k) := by
  induction s generalizing x k with
  | nil => exact .refl _
  | cons a s ih =>
    obtain ⟨h,r⟩ := a
    have h₁ := ih x (idReturn (h-1) r::k)
    exact h₁.trans (Path.next 0 (.inr rfl) (.refl _))

theorem atomIdGuard (h : Nat) (r : Bool) (x : V) :
    atom (idGuard h r x) = atom x := by
  unfold idGuard
  simp only [atom]
  cases e : atom x with
  | none => rfl
  | some z =>
    obtain ⟨c,i,u⟩ := z
    cases r <;> simp [Link.get]

theorem atomGuards (s : List Guard) (x : V) : atom (guards s x)=atom x := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    obtain ⟨h,r⟩ := a
    exact (atomIdGuard h r _).trans ih

theorem atomArgs (s : List Guard) (x : V) : atom (args s x)=atom x := by
  induction s generalizing x with
  | nil => rfl
  | cons a s ih =>
    obtain ⟨h,r⟩ := a
    exact (ih _).trans (atomIdGuard _ _ _)

theorem atomAfterReturns (s : List Guard) (x : V) : atom (afterReturns s x)=atom x :=
  atomGuards _ _

def numeralGuards (t : Nat) : List Guard :=
  [(t+4,false),(t+3,true),(t+2,false),(t+2,false),(t+3,true),(t+4,false)]
def iterGuardList (t : Nat) : List Guard :=
  (t+4,false)::((numeralGuards t).map (fun (h,r)=>(h-1,r)))++[(t+4,false)]
def stepGuardList (t : Nat) : List Guard :=
  (t+4,false)::((numeralGuards t).reverse.map (fun (h,r)=>(h-1,!r)))++[(t+4,false)]

def savedStep (t p n : Nat) (l : List V) : V :=
  args (numeralGuards t) (wrap (t+4) (.clos (p+2) (replyBox t n::l)))

theorem savedStepCall (t p n : Nat) (l : List V) :
    wrap (t+4) (savedStep t p n l) =
     guards (stepGuardList t) (.clos (p+2) (replyBox t n::l)) := rfl

theorem iterCall (t p n : Nat) (l : List V) :
    wrap (t+4) (afterReturns (numeralGuards t) (wrap (t+4) (.iter n (savedStep t p n l)))) =
      guards (iterGuardList t) (.iter n (savedStep t p n l)) := rfl

theorem numeralCall (t n : Nat) :
    wrap (t+4) (replyBox t n) = guards (numeralGuards t) (.num n true) := rfl

theorem numeralPositive (t : Nat) : ∀ a∈numeralGuards t, 0<a.1 := by
  intro a ha; simp [numeralGuards] at ha
  grind

theorem iterPositive (t : Nat) : ∀ a∈iterGuardList t, 0<a.1 := by
  intro a ha; simp [iterGuardList,numeralGuards] at ha
  grind

theorem stepPositive (t : Nat) : ∀ a∈stepGuardList t, 0<a.1 := by
  intro a ha; simp [stepGuardList,numeralGuards] at ha
  grind

-- All five selected build choices and the actual calls to the numeral and iterator.
theorem loopSetup (g t p n : Nat) (x a : V) (l : List V) (k : List I) :
    Path g (t+4) (.run x (.build (p+5) (replyBox t n::a::l)::k))
      (.run (args (iterGuardList t) a)
        (.loop n (savedStep t p n (a::l))::returns (iterGuardList t) k)) := by
  take_step 2
  clear_step
  take_step 2
  clear_step
  take_step 0
  simp only [step,clock,pick,List.getElem?_cons_zero,Nat.zero_mod,Nat.zero_div]
  take_step 0
  clear_step
  take_step 1
  clear_step
  -- call the numerical argument, which builds the guarded iterator
  change Path g (t+4) (.run (wrap (t+4) (.clos (p+2) (replyBox t n::a::l)))
    (.call (wrap (t+4) (replyBox t n))::.second (p+4) (replyBox t n::a::l)::k)) _
  rw [numeralCall]
  refine (guardPeel g (t+4) (numeralGuards t) _ _ _ (numeralPositive t)).trans ?_
  take_step 0
  change Path g (t+4) (.run (wrap (t+4) (.iter n (savedStep t p n (a::l))))
      (returns (numeralGuards t) (.second (p+4) (replyBox t n::a::l)::k))) _
  refine (guardReturn g (t+4) (numeralGuards t) _ _).trans ?_
  take_step 0
  clear_step
  take_step 5
  simp only [step,clock,pick]
  -- literal index 1 lies in a list with at least two entries.
  simp
  change Path g (t+4) (.run a (.call (wrap (t+4) (afterReturns (numeralGuards t)
      (wrap (t+4) (.iter n (savedStep t p n (a::l))))))::k)) _
  rw [iterCall]
  refine (guardPeel g (t+4) (iterGuardList t) _ _ _ (iterPositive t)).trans ?_
  exact Path.next 0 (.inr rfl) (.refl _)

#print axioms guardPeel
#print axioms guardReturn
#print axioms loopSetup
end NativeQuery.ClockGatePaths
