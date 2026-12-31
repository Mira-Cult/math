import OrdinalAnalysisExamples.CoverSearch

/-! Proof-erased executable unbounded numerical search. Termination is
justified from the existence of a successful legal request; no witness
is chosen to determine the runtime program. -/
set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.CoverSearch

def advanceSearch (f : Nat → Bool) (y x : Nat) : Prop :=
  y = x+1 ∧ f x = false

theorem accDistance (f : Nat → Bool) (n m : Nat)
    (yes : f (n+m) = true) : Acc (advanceSearch f) n := by
  induction m generalizing n with
  | zero =>
    constructor
    intro y h
    have : f n = false := h.2
    simp_all
  | succ m ih =>
    constructor
    intro y h
    apply ih y
    have eq : y + m = n + (m+1) := by have := h.1; omega
    rwa [eq]

theorem searchAcc (f : Nat → Bool) (start : Nat)
    (h : ∃ a, start ≤ a ∧ f a = true) : Acc (advanceSearch f) start := by
  obtain ⟨a,le,yes⟩ := h
  apply accDistance f start (a-start)
  rwa [Nat.add_sub_of_le le]

/-- The recursive call is the ordinary numerical increment. The only
additional input, its accessibility proof, is erased at execution. -/
def searchLoop (f : Nat → Bool) (n : Nat)
    (h : Acc (advanceSearch f) n) : Nat :=
  Acc.rec (motive := fun _ _ => Nat) (fun x _ rec =>
    if yes : f x = true then x
    else rec (x+1) ⟨rfl,Bool.eq_false_iff.mpr yes⟩) h

theorem searchLoopSpec (f : Nat → Bool) (n : Nat)
    (ac : Acc (advanceSearch f) n) : f (searchLoop f n ac) = true := by
  induction ac with
  | intro x h ih =>
    change f (if yes : f x = true then x
      else searchLoop f (x+1) (h _ ⟨rfl,Bool.eq_false_iff.mpr yes⟩)) = true
    by_cases yes : f x = true
    · rw [dite_eq_left yes]
      exact yes
    · rw [dite_eq_right yes]
      exact ih (x+1) ⟨rfl,Bool.eq_false_iff.mpr yes⟩

/-- This is a computable (not noncomputable) definition using a proof
of termination on the input. -/
def search (f : Nat → Bool) (h : ∃ a, f a = true) : Nat :=
  searchLoop f 0 (searchAcc f 0 (by obtain ⟨a,ha⟩ := h; exact ⟨a,Nat.zero_le _,ha⟩))

theorem searchSpec (f : Nat → Bool) (h : ∃ a, f a = true) :
    f (search f h) = true :=
  searchLoopSpec _ _ _

variable {T : Tree} {D : Nat → Nat → Bool}
theorem hasWitness (check : History → Bool)
    (exactCheck : ∀ p, check p = true ↔ T.legal p) (v : Label T D)
    (cover : Cover.Local (fun x y => D x y = true) (val v) (r:=Edge T))
    (p : History) (d : Nat) (ok : check p = true ∧ D d (v.value p) = true) :
    ∃ n, test check v p d n = true := by
  obtain ⟨fuel,n,found,_,_⟩ := localSearch check exactCheck v cover p
    ((exactCheck p).mp ok.1) d ok.2
  exact ⟨n,seekSound found⟩

/-- A type-valued operational selection dictionary. It carries actual code:
test candidates in increasing numerical order until one works. Outside
a valid request return zero. -/
def ofLocalExecutable (check : History → Bool)
    (exactCheck : ∀ p, check p = true ↔ T.legal p) (v : Label T D)
    (cover : Cover.Local (fun x y => D x y = true) (val v) (r:=Edge T)) :
    ChoiceMap T v := by
  let pick (p : History) (d : Nat) : Nat :=
    if ok : check p = true ∧ D d (v.value p) = true then
      search (test check v p d) (hasWitness check exactCheck v cover p d ok)
    else 0
  refine ⟨pick,?_⟩
  intro p d hp hd
  dsimp [pick]
  split
  · rename_i ok
    have hit := searchSpec (test check v p d) (hasWitness check exactCheck v cover p d ok)
    simp only [test,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at hit
    exact ⟨(exactCheck _).mp hit.1,hit.2⟩
  · rename_i notOk
    exact False.elim (notOk ⟨(exactCheck p).mpr hp,hd⟩)

/-- Executable comparison map on legal histories from exact-label data
via the terminating search above. -/
def executableComparison (check : History → Bool)
    (exactCheck : ∀ p, check p = true ↔ T.legal p) (v : Label T D)
    (cover : Cover.Local (fun x y => D x y = true) (val v) (r:=Edge T))
    (chain : ∀ {x y z}, D x y = true → D y z = true → D x z = true)
    (p : {p : History // T.legal p}) :
    ComparisonMap (descentTree D (val v p)) T p :=
  choiceComparison v (ofLocalExecutable check exactCheck v cover) chain p

/- A compiled run, not a Classical.choose witness. -/
#eval search (fun n => n == 17) ⟨17,rfl⟩

#print axioms searchSpec
#print axioms ofLocalExecutable
#print axioms executableComparison
end OrdinalProperties.CoverSearch
