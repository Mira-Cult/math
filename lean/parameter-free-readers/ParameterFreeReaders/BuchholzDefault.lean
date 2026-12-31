import ParameterFreeReaders.BuchholzSyntax

namespace ParameterFreeReaders.Buchholz

/-- The distinguished high-domain branch. At zero the seed is the
numeric limit D₀1, not the successor D₀0. -/
def highSeed (μ : Nat) : Term :=
  match μ with
  | 0 => D 0 (D 0 .zero)
  | n+1 => D (n+1) .zero

/-- Default fundamental step in the raw finite-term grammar: choose the
successor predecessor, numerical branch zero, or the distinguished high
branch. In each nonzero argument case the lifted branch is precisely the
default branch of the surrounding D-operation. -/
def defaultStep : Term → Term
  | .zero => .zero
  | .cons i a (.cons j b t) => .cons i a (defaultStep (.cons j b t))
  | .cons 0 .zero .zero => .zero
  | .cons (i+1) .zero .zero => highSeed i
  | .cons i (.cons j b t) .zero => D i (defaultStep (.cons j b t))

/-- Default deletion requires no ambient ordinal assignment at all.
Weight 3^i for each written principal D_i pays for the exceptional
D_1 0 → D_0 1 step as well as the ordinary structural deletions. -/
def defaultWeight : Term → Nat
  | .zero => 0
  | .cons i a t => 3^i + defaultWeight a + defaultWeight t

theorem seedWeight (i : Nat) : defaultWeight (highSeed i)<3^(i+1) := by
  cases i with
  | zero => decide
  | succ i =>
    change 3^(i+1)+0+0<3^(i+1+1)
    rw [Nat.pow_succ]
    have hp : 0<3^(i+1) := Nat.pow_pos (by decide)
    omega

theorem defaultWeightDecrease (t : Term) (ht : t≠.zero) :
    defaultWeight (defaultStep t)<defaultWeight t := by
  induction t with
  | zero => contradiction
  | cons i a t ia it =>
    cases t with
    | cons j b t =>
      have h := it (by intro e; cases e)
      change 3^i+defaultWeight a+defaultWeight (defaultStep (.cons j b t))<
        3^i+defaultWeight a+defaultWeight (.cons j b t)
      omega
    | zero =>
      cases a with
      | zero =>
        cases i with
        | zero => decide
        | succ i => exact seedWeight i
      | cons j b t =>
        have h := ia (by intro e; cases e)
        simp only [defaultStep,D,defaultWeight]
        simp only [defaultWeight] at h
        omega

theorem seedBelow (i : Nat) : LT (highSeed i) (D (i+1) .zero) := by
  cases i <;> exact .index (by omega)

theorem defaultStepStrict (t : Term) (ht : t≠.zero) : LT (defaultStep t) t := by
  induction t with
  | zero => contradiction
  | cons i a t ia it =>
    cases t with
    | cons j b t => exact .tail (it (by intro e; cases e))
    | zero =>
      cases a with
      | zero =>
        cases i with
        | zero => exact .zero
        | succ i => exact seedBelow i
      | cons j b t =>
        rw [defaultStep,D]
        exact .arg (ia (by intro e;cases e))

inductive DefaultPath : Term → List Term → Type where
  | done : DefaultPath .zero []
  | step {t : Term} {xs : List Term} : t≠.zero → DefaultPath (defaultStep t) xs →
      DefaultPath t (defaultStep t::xs)

/-- Literal finite certificate of default deletion. The recursion is
computable and bounded by the explicit weighted syntax measure. -/
def deleteRaw (t : Term) : {xs : List Term // Nonempty (DefaultPath t xs)} :=
  if h : t=.zero then
    ⟨[],by rw [h]; exact ⟨.done⟩⟩
  else
    let d := deleteRaw (defaultStep t)
    ⟨defaultStep t::d.val,by obtain ⟨p⟩ := d.property; exact ⟨.step h p⟩⟩
termination_by defaultWeight t
decreasing_by exact defaultWeightDecrease t h

theorem DefaultPath.lengthLe {t xs} (d : DefaultPath t xs) : xs.length≤defaultWeight t := by
  induction d with
  | done => decide
  | @step t xs h dp ih =>
    have hd := defaultWeightDecrease t h
    simp only [List.length_cons]
    omega

theorem DefaultPath.lastZero {t xs} (d : DefaultPath t xs) :
    (t::xs).getLast (by simp)=.zero := by
  induction d with
  | done => rfl
  | step h dp ih =>
    simp only [List.getLast_cons_cons]
    exact ih

theorem deleteRawLength (t : Term) : (deleteRaw t).val.length≤defaultWeight t := by
  obtain ⟨d⟩ := (deleteRaw t).property
  exact d.lengthLe

#print axioms defaultWeightDecrease
#print axioms defaultStepStrict
#print axioms deleteRawLength

end ParameterFreeReaders.Buchholz
