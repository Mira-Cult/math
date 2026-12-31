
import Std

/-! Literal finite-index Buchholz term syntax (words of principal
letters). This is a syntax and generator lemma package, not an ordinal
interpretation or the 2010 infinitary proof-normalization calculus. -/
namespace ParameterFreeReaders.Buchholz

inductive Term where
  | zero : Term
  | cons : Nat → Term → Term → Term
  deriving DecidableEq, Repr

def D (i : Nat) (t : Term) : Term := .cons i t .zero

inductive LT : Term → Term → Prop where
  | zero {i a t} : LT .zero (.cons i a t)
  | index {i j a b t u} : i<j → LT (.cons i a t) (.cons j b u)
  | arg {i a b t u} : LT a b → LT (.cons i a t) (.cons i b u)
  | tail {i a t u} : LT t u → LT (.cons i a t) (.cons i a u)

theorem irrefl (t : Term) : ¬LT t t := by
  induction t with
  | zero => intro h; cases h
  | cons i a t ia it =>
    intro h
    cases h with
    | index h => omega
    | arg h => exact ia h
    | tail h => exact it h

theorem trans {t u v : Term} (h : LT t u) (h' : LT u v) : LT t v := by
  induction h generalizing v with
  | zero => cases h' <;> exact .zero
  | index h =>
    cases h' with
    | index h' => exact .index (Nat.lt_trans h h')
    | arg => exact .index h
    | tail => exact .index h
  | arg h ih =>
    cases h' with
    | index h' => exact .index h'
    | arg h' => exact .arg (ih h')
    | tail => exact .arg h
  | tail h ih =>
    cases h' with
    | index h' => exact .index h'
    | arg h' => exact .arg h'
    | tail h' => exact .tail (ih h')

theorem trichotomy (t u : Term) : LT t u ∨ t=u ∨ LT u t := by
  induction t generalizing u with
  | zero =>
    cases u with
    | zero => exact Or.inr (Or.inl rfl)
    | cons => exact Or.inl .zero
  | cons i a t ia it =>
    cases u with
    | zero => exact Or.inr (Or.inr .zero)
    | cons j b u =>
      by_cases hij : i<j
      · exact Or.inl (.index hij)
      by_cases hji : j<i
      · exact Or.inr (Or.inr (.index hji))
      have he : i=j := by omega
      subst j
      rcases ia b with hab|hab|hab
      · exact Or.inl (.arg hab)
      · subst b
        rcases it u with htu|htu|htu
        · exact Or.inl (.tail htu)
        · subst u; exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (.tail htu))
      · exact Or.inr (Or.inr (.arg hab))

def before : Term → Term → Bool
  | .zero,.zero => false
  | .zero,.cons .. => true
  | .cons ..,.zero => false
  | .cons i a t,.cons j b u =>
    if i<j then true else if i≠j then false
    else if before a b then true else if a=b then before t u else false
termination_by a b => sizeOf a + sizeOf b

theorem before_iff (t u : Term) : before t u=true ↔ LT t u := by
  induction t generalizing u with
  | zero =>
    cases u with
    | zero => simp [before]; intro h; cases h
    | cons => simp [before]; exact .zero
  | cons i a t ia it =>
    cases u with
    | zero => simp [before]; intro h; cases h
    | cons j b u =>
      by_cases hij : i<j
      · simp [before,hij]; exact .index hij
      by_cases he : i=j
      · subst j
        by_cases hab : before a b=true
        · simp [before,hab]; exact .arg ((ia b).mp hab)
        · by_cases eq : a=b
          · subst b
            simp [before,hab,it]
            constructor
            · exact .tail
            · intro h
              cases h with
              | index h => omega
              | arg h => exact False.elim (hab ((ia a).mpr h))
              | tail h => exact h
          · simp [before,hab,eq]
            intro h
            cases h with
            | index h => omega
            | arg h => exact hab ((ia b).mpr h)
            | tail => exact eq rfl
      · simp [before,hij,he]
        intro h
        cases h with
        | index h => exact hij h
        | arg => exact he rfl
        | tail => exact he rfl

/-- G_i traverses every principal of index at least i and includes its
argument; F_i stops at the first principal of exactly index i. -/
def G (i : Nat) : Term → List Term
  | .zero => []
  | .cons j a t => (if j<i then [] else a::G i a) ++ G i t

def F (i : Nat) : Term → List Term
  | .zero => []
  | .cons j a t => (if j=i then [a] else if i<j then F i a else []) ++ F i t

def O (i : Nat) (t : Term) : Prop := ∀ a, a∈G i t → LT a t

def headLE (i : Nat) (a : Term) : Term → Prop
  | .zero => True
  | .cons j b _ => j<i ∨ (j=i ∧ (LT b a ∨ b=a))

def Legal : Term → Prop
  | .zero => True
  | .cons i a t => Legal a ∧ Legal t ∧ O i a ∧ headLE i a t

theorem F_subset_G (i : Nat) (t : Term) {u : Term} (h : u∈F i t) : u∈G i t := by
  induction t with
  | zero => simp [F] at h
  | cons j a t ia it =>
    simp only [F,List.mem_append] at h
    rcases h with h|h
    · by_cases he : j=i
      · subst j
        simp [G] at *
        exact Or.inl h
      · by_cases hj : i<j
        · simp [he,hj] at h
          simp [G,show ¬ j<i by omega]
          exact Or.inr (Or.inl (ia h))
        · simp [he,hj] at h
    · simp only [G,List.mem_append]
      exact Or.inr (it h)

theorem G_mono {i j : Nat} (hij : i≤j) (t : Term) {u : Term}
    (h : u∈G j t) : u∈G i t := by
  induction t with
  | zero => simp [G] at h
  | cons k a t ia it =>
    simp only [G,List.mem_append] at h ⊢
    rcases h with h|h
    · by_cases hk : k<j
      · simp [hk] at h
      · simp [hk,show ¬ k<i by omega] at h ⊢
        rcases h with h|h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr (ia h))
    · exact Or.inr (it h)

theorem F_size (i : Nat) (t : Term) {u : Term} (h : u∈F i t) :
    sizeOf u<sizeOf t := by
  induction t with
  | zero => simp [F] at h
  | cons j a t ia it =>
    simp only [F,List.mem_append] at h
    rcases h with h|h
    · by_cases he : j=i
      · simp [he] at h
        subst u
        simp; omega
      · by_cases hj : i<j
        · simp [he,hj] at h
          have := ia h
          simp; omega
        · simp [he,hj] at h
    · have := it h
      simp; omega

theorem F_legal (i : Nat) (t : Term) {u : Term} (ht : Legal t)
    (h : u∈F i t) : Legal u ∧ O i u := by
  induction t with
  | zero => simp [F] at h
  | cons j a t ia it =>
    rcases ht with ⟨ha,ht,ho,_⟩
    simp only [F,List.mem_append] at h
    rcases h with h|h
    · by_cases he : j=i
      · subst j
        simp at h
        subst u
        exact ⟨ha,ho⟩
      · by_cases hj : i<j
        · simp [he,hj] at h
          exact ia ha h
        · simp [he,hj] at h
    · exact it ht h

theorem F_nested {i j : Nat} (hij : i<j) (t : Term) {u v : Term}
    (hu : u∈F j t) (hv : v∈F i u) : v∈F i t := by
  induction t with
  | zero => simp [F] at hu
  | cons k a t ia it =>
    simp only [F,List.mem_append] at hu ⊢
    rcases hu with hu|hu
    · by_cases he : k=j
      · subst k
        simp at hu
        subst u
        exact Or.inl (by simpa [show j≠i by omega,hij] using hv)
      · by_cases hj : j<k
        · simp [he,hj] at hu
          exact Or.inl (by simpa [show k≠i by omega,show i<k by omega] using ia hu)
        · simp [he,hj] at hu
    · exact Or.inr (it hu)

#print axioms before_iff
#print axioms F_subset_G
#print axioms G_mono
#print axioms F_size
#print axioms F_legal
#print axioms F_nested

end ParameterFreeReaders.Buchholz

