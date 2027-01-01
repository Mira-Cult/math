import GradedClocks.Internal.ApertureGradedSafe
set_option autoImplicit false
namespace Aperture.Graded

def outsideZero (g d : Nat) : Env :=
  fun i => if i=0 then only 0 (Ground g d) else empty

theorem outsideZeroRole (g d c i : Nat) (u : V)
    (h : Role (outsideZero g d) c i u) : c=0 ∧ i=0 ∧ Ground g d u := by
  cases c with
  | zero =>
    by_cases hi:i=0
    · subst i
      change Ground g d u at h
      exact ⟨rfl,rfl,h⟩
    · simp [Role,outsideZero,hi,empty] at h
  | succ c =>
    by_cases hi:i=0
    · simp [Role,outsideZero,hi,only,empty] at h
    · simp [Role,outsideZero,hi,empty] at h

theorem outsideZeroAtom {g d : Nat} {f : V} (hf : Safe g d (outsideZero g d) d f)
    (c i : Nat) (u : V) (e : atom (wrap d f) = some (c,i,u)) :
    c=0 ∧ i=0 ∧ Ground g d u :=
  outsideZeroRole g d c i u ((inspect hf).1 c i u e)

theorem outsideZeroObserve {g d : Nat} {f : V}
    (hf : Safe g d (outsideZero g d) d f) (k : List I) :
    Stops (clock g d) (.run f (.observe::k)) := by
  apply Stops.next
  intro a
  simp only [step,clock]
  cases e : atom (wrap d f) with
  | none => exact .blocked
  | some v =>
    obtain ⟨c,i,u⟩ := v
    obtain ⟨rfl,rfl,hu⟩ := outsideZeroAtom hf c i u e
    cases u with
    | endMark => exact .done _
    | gate q => exact hu f k
    | _ => exact .blocked

theorem outsideZeroDot (g d : Nat) :
    Safe g d (outsideZero g d) d (wrap d .dot) := by
  apply install
  refine ⟨?_,?_,?_⟩
  · intro c i u eq
    simp [atom] at eq
    obtain ⟨rfl,rfl,rfl⟩ := eq
    change Ground g d .endMark
    trivial
  · intro f hf k post
    apply Stops.next
    intro a
    apply post
    apply tagSafe
    change Role (outsideZero g d) 0 0 (.gate f)
    change Ground g d (.gate f)
    intro x j
    exact .next fun n => (inspect hf).2.1 _ (numSafe n true) (.observe::j)
      fun _ hy => outsideZeroObserve hy j
  · intro X k post
    exact .next fun _ => .blocked

theorem outsideZeroStops (g d : Nat) : Stops (clock g d) start := by
  have pool : Pool g d (outsideZero g d) [wrap d .dot] := by
    intro x hx
    obtain rfl:=List.mem_singleton.mp hx
    exact outsideZeroDot g d
  exact .next fun n => buildSafe n pool .dot [.observe] fun _ hy=>outsideZeroObserve hy []

theorem outsideZeroHitBlocked {g d : Nat} {f : V}
    (hf : Safe g d (outsideZero g d) d f) (z c : Nat) (k : List I) :
    hit d z false c f k = .blocked := by
  unfold hit
  split
  · rfl
  · simp only [Bool.false_eq_true,ite_false]
    cases ha : atom (wrap d f) with
    | none => rfl
    | some u =>
      obtain ⟨b,i,v⟩ := u
      obtain ⟨rfl,rfl,hv⟩ := outsideZeroAtom hf b i v ha
      have hs : saved v = false := by cases v <;> simp [Ground,saved] at hv ⊢
      simp [hs]

#print axioms outsideZeroAtom
#print axioms outsideZeroStops
#print axioms outsideZeroHitBlocked
end Aperture.Graded
