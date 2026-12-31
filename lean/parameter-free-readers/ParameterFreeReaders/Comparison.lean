import ParameterFreeReaders.History

namespace ParameterFreeReaders

namespace KB

theorem irrefl (xs : List Nat) : ¬KB xs xs := by
  induction xs with
  | nil => intro h; cases h
  | cons i xs ih =>
    intro h
    cases h with
    | smaller hi => omega
    | same hs => exact ih hs

theorem trans {xs ys zs : List Nat} (hxy : KB xs ys) (hyz : KB ys zs) : KB xs zs := by
  induction hxy generalizing zs with
  | extendRoot => cases hyz
  | smaller hlt =>
    cases hyz with
    | extendRoot => exact .extendRoot
    | smaller h => exact .smaller (Nat.lt_trans hlt h)
    | same _ => exact .smaller hlt
  | same hxy ih =>
    cases hyz with
    | extendRoot => exact .extendRoot
    | smaller h => exact .smaller h
    | same h => exact .same (ih h)

theorem trichotomy (xs ys : List Nat) : KB xs ys ∨ xs=ys ∨ KB ys xs := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact Or.inr (Or.inl rfl)
    | cons => exact Or.inr (Or.inr .extendRoot)
  | cons i xs ih =>
    cases ys with
    | nil => exact Or.inl .extendRoot
    | cons j ys =>
      by_cases hij : i<j
      · exact Or.inl (.smaller hij)
      by_cases hji : j<i
      · exact Or.inr (Or.inr (.smaller hji))
      have h : i=j := by omega
      subst j
      rcases ih ys with h | h | h
      · exact Or.inl (.same h)
      · subst ys; exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (.same h))

def lt : List Nat → List Nat → Bool
  | [], _ => false
  | _::_, [] => true
  | i::xs, j::ys => if i < j then true else if i=j then lt xs ys else false

theorem lt_iff (xs ys : List Nat) : lt xs ys = true ↔ KB xs ys := by
  induction xs generalizing ys with
  | nil =>
    constructor
    · simp [lt]
    · intro h; cases h
  | cons i xs ih =>
    cases ys with
    | nil =>
      simp [lt]
      exact .extendRoot
    | cons j ys =>
      by_cases hij : i<j
      · simp [lt,hij]
        exact .smaller hij
      by_cases heq : i=j
      · subst j
        simp [lt,ih]
        constructor
        · exact .same
        · intro h
          cases h with
          | smaller hh => omega
          | same hh => exact hh
      · simp [lt,hij,heq]
        intro h
        cases h with
        | smaller hh => exact hij hh
        | same => exact heq rfl

end KB

/-- Invalid codes occupy an initial block ordered by their natural code.
Valid codes are compared by the order supplied by the decoder. This
models the paper's total-domain convention without choosing a particular
integer encoding or claiming that a supplied decoder is PR. -/
inductive Padded {V : Type} (decode : Nat → Option V) (r : V → V → Prop) :
    Nat → Nat → Prop where
  | invalid {i j} : decode i = none → decode j = none → i<j → Padded decode r i j
  | before {i j y} : decode i = none → decode j = some y → Padded decode r i j
  | valid {i j x y} : decode i = some x → decode j = some y → r x y → Padded decode r i j

namespace Padded
variable {V : Type} {decode : Nat → Option V} {r : V → V → Prop}

theorem invalid_acc (i : Nat) (hi : decode i=none) :
    Acc (Padded decode r) i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    apply Acc.intro
    intro j h
    cases h with
    | invalid hj hi' hlt => exact ih j hlt hj
    | before _ hi' => simp [hi] at hi'
    | valid _ hi' _ => simp [hi] at hi'

theorem valid_acc {v : V} (h : Acc r v) :
    ∀ i, decode i = some v → Acc (Padded decode r) i := by
  induction h with
  | intro v hp ih =>
    intro i hi
    apply Acc.intro
    intro j h
    cases h with
    | invalid _ hj _ => simp [hi] at hj
    | before hj _ => exact invalid_acc j hj
    | valid hj hi' hlt =>
      rw [hi] at hi'
      cases hi'
      exact ih _ hlt j hj

theorem wellFounded (hw : WellFounded r) : WellFounded (Padded decode r) := by
  constructor
  intro i
  cases h : decode i with
  | none => exact invalid_acc i h
  | some v => exact valid_acc (hw.apply v) i h

theorem trichotomy (tr : ∀ x y : V, r x y ∨ x=y ∨ r y x)
    (injectiveValid : ∀ i j v, decode i=some v → decode j=some v → i=j)
    (i j : Nat) : Padded decode r i j ∨ i=j ∨ Padded decode r j i := by
  cases hi : decode i with
  | none =>
    cases hj : decode j with
    | none =>
      by_cases h : i<j
      · exact Or.inl (.invalid hi hj h)
      by_cases h' : j<i
      · exact Or.inr (Or.inr (.invalid hj hi h'))
      exact Or.inr (Or.inl (by omega))
    | some y => exact Or.inl (.before hi hj)
  | some x =>
    cases hj : decode j with
    | none => exact Or.inr (Or.inr (.before hj hi))
    | some y =>
      rcases tr x y with hr | hxy | hr
      · exact Or.inl (.valid hi hj hr)
      · subst y; exact Or.inr (Or.inl (injectiveValid i j x hi hj))
      · exact Or.inr (Or.inr (.valid hj hi hr))

theorem irrefl (irr : ∀ x : V, ¬r x x) (i : Nat) :
    ¬Padded decode r i i := by
  intro h
  cases h with
  | invalid _ _ hi => omega
  | before hnone hsome => rw [hnone] at hsome; contradiction
  | valid hi hj hr =>
    rw [hi] at hj; cases hj
    exact irr _ hr

theorem trans (tr : ∀ {x y z : V}, r x y → r y z → r x z)
    {i j k} (hij : Padded decode r i j) (hjk : Padded decode r j k) :
    Padded decode r i k := by
  cases hij with
  | invalid hi hj hij =>
    cases hjk with
    | invalid hj' hk hjk => exact .invalid hi hk (Nat.lt_trans hij hjk)
    | before hj' hk => exact .before hi hk
    | valid hj' hk _ => rw [hj] at hj'; contradiction
  | before hi hj =>
    cases hjk with
    | invalid hj' _ _ => rw [hj] at hj'; contradiction
    | before hj' _ => rw [hj] at hj'; contradiction
    | valid _ hk _ => exact .before hi hk
  | valid hi hj hij =>
    cases hjk with
    | invalid hj' _ _ => rw [hj] at hj'; contradiction
    | before hj' _ => rw [hj] at hj'; contradiction
    | valid hj' hk hjk =>
      rw [hj] at hj'
      cases hj'
      exact .valid hi hk (tr hij hjk)

end Padded

/-- A numerical decoder into valid execution histories yields a
well-founded padded numerical relation. The decoder itself still needs
a code-correctness and effectiveness theorem for an exact concrete
primitive-recursive presentation. -/
theorem closedReader_padded_wf {t a} (h : Typed [] t a) (op : Op)
    (decode : Nat → Option (LegalHistory op t)) :
    WellFounded (Padded decode (fun x y => KB x.val y.val)) :=
  Padded.wellFounded (closedReader_history_wf h op)

#print axioms KB.irrefl
#print axioms KB.trans
#print axioms KB.trichotomy
#print axioms Padded.wellFounded
#print axioms closedReader_padded_wf

end ParameterFreeReaders
