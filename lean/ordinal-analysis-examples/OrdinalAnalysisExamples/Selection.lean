import OrdinalAnalysisExamples.Comparison

/-!
Search terms · exact selection | cofinal family | odd rank | witnessed admission |
bounded depth trees | choice of proof index | first entry stage

Inputs below have finite rank. For a chain the dummy argument t is ignored.
For a question the height of its branch includes the edge on answer t.
-/

set_option autoImplicit false
set_option warningAsError true

namespace OrdinalProperties.Selection

inductive Input where
  | even (n : Nat)
  | ask (n : Nat)
  | witness (n t : Nat)
  deriving DecidableEq, Repr

def admitted (h : Hit) : Input → Bool
  | .witness n t => h n t
  | _ => true

def branch (h : Hit) (t : Nat) : Input → Nat
  | .even n => 2*n
  | .ask n => 2*n+1 + (if h n t then 1 else 0)
  | .witness n _ => 2*n+1

def Realizes (h : Hit) (q : Input) (r : Nat) : Prop :=
  admitted h q = true ∧ (∀ t, branch h t q ≤ r) ∧ ∃ t, branch h t q = r

structure Selector (h : Hit) where
  select : Nat → Input
  exactRank : ∀ r, Realizes h (select r) r

variable {h : Hit}

theorem cofinal (h : Hit) (n : Nat) :
    n ≤ 2*n ∧ Realizes h (.even n) (2*n) :=
  ⟨by omega, rfl, fun _ => Nat.le_refl _, 0, rfl⟩

theorem askHit (n t : Nat) (found : h n t = true) :
    Realizes h (.ask n) (2*n+2) := by
  refine ⟨rfl, ?_, t, ?_⟩
  · intro u
    simp only [branch]
    split <;> omega
  · simp [branch, found]

theorem askMiss (n : Nat) (no : ∀ t, h n t = false) :
    Realizes h (.ask n) (2*n+1) := by
  exact ⟨rfl, fun t => by simp [branch, no t], 0, by simp [branch, no 0]⟩

theorem witnessed (n t : Nat) (yes : h n t = true) :
    Realizes h (.witness n t) (2*n+1) :=
  ⟨yes, fun _ => Nat.le_refl _, 0, rfl⟩

theorem allRanks (h : Hit) (r : Nat) : ∃ q, Realizes h q r := by
  have casesR : r = 2 * (r / 2) ∨ r = 2 * (r / 2) + 1 := by omega
  rcases casesR with a|b
  · exact ⟨_, a.symm ▸ (cofinal h (r/2)).2⟩
  · by_cases has : ∃ t, h (r/2) t = true
    · obtain ⟨t,yes⟩ := has
      exact ⟨_, b.symm ▸ witnessed _ t yes⟩
    · have no : ∀ t, h (r/2) t = false := by
        intro t
        cases eq : h (r/2) t with
        | false => rfl
        | true => exact False.elim (has ⟨t,eq⟩)
      exact ⟨_, b.symm ▸ askMiss _ no⟩

def isWitness : Input → Bool
  | .witness .. => true
  | _ => false

theorem odd {n : Nat} {q : Input} (exactRank : Realizes h q (2*n+1)) :
    isWitness q = true ↔ ∃ t, h n t = true := by
  obtain ⟨ok,upper,u,attain⟩ := exactRank
  cases q with
  | even m =>
    simp only [branch] at attain
    omega
  | ask m =>
    have eq : m = n := by
      simp only [branch] at attain
      split at attain <;> omega
    subst m
    constructor
    · intro hn
      contradiction
    · rintro ⟨t,ht⟩
      have bad := upper t
      simp [branch, ht] at bad
      omega
  | witness m t =>
    have eq : m = n := by
      simp only [branch] at attain
      omega
    subst m
    exact iff_of_true rfl ⟨t,ok⟩

theorem selectorDecides (s : Selector h) (n : Nat) :
    isWitness (s.select (2*n+1)) = true ↔ ∃ t, h n t = true :=
  odd (s.exactRank _)

theorem changeValue {q : Input} {m n : Nat} (same : n = m)
    (a : Realizes h q m) : Realizes h q n := same.symm ▸ a

def ofTimes (w : Times h) : Selector h where
  select r :=
    let m := r / 2
    if r = 2*m then .even m else
    if h m (w.time m) then .witness m (w.time m) else .ask m
  exactRank := by
    intro r
    dsimp only
    split
    · rename_i even
      exact changeValue even (cofinal h (r/2)).2
    · have value : r = 2 * (r / 2) + 1 := by omega
      split
      · rename_i yes
        exact changeValue value (witnessed _ _ yes)
      · rename_i no
        have absent : ∀ t, h (r/2) t = false := by
          intro t
          cases eq : h (r/2) t with
          | false => rfl
          | true => exact False.elim (no (by rw [w.found _ _ eq]; exact eq))
        exact changeValue value (askMiss _ absent)

#print axioms cofinal
#print axioms allRanks
#print axioms selectorDecides
#print axioms ofTimes

end OrdinalProperties.Selection
