
import OrdinalAnalysisAdaptersBuchholzMathlib436.FullStrict

/-! Literal finite-index Buchholz term syntax (words of principal
letters). This is a syntax and generator lemma package, not an ordinal
interpretation or the 2010 infinitary proof-normalization calculus. -/
namespace ClassicalBuchholz.Indexed

variable (I : Type) [LinearOrder I]

inductive Term where
  | zero : Term
  | cons : I → Term → Term → Term
  deriving DecidableEq, Repr

variable {I}

def D (i : I) (t : Term I) : Term I := .cons i t .zero

inductive LT : Term I → Term I → Prop where
  | zero {i a t} : LT .zero (.cons i a t)
  | index {i j a b t u} : i < j → LT (.cons i a t) (.cons j b u)
  | arg {i a b t u} : LT a b → LT (.cons i a t) (.cons i b u)
  | tail {i a t u} : LT t u → LT (.cons i a t) (.cons i a u)

theorem irrefl (t : Term I) : ¬LT t t := by
  induction t with
  | zero => intro h; cases h
  | cons i a t ia it =>
    intro h
    cases h with
    | index h => exact (lt_irrefl _ h).elim
    | arg h => exact ia h
    | tail h => exact it h

theorem trans {t u v : Term I} (h : LT t u) (h' : LT u v) : LT t v := by
  induction h generalizing v with
  | zero => cases h' <;> exact .zero
  | index h =>
    cases h' with
    | index h' => exact .index (lt_trans h h')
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

theorem trichotomy (t u : Term I) : LT t u ∨ t=u ∨ LT u t := by
  induction t generalizing u with
  | zero =>
    cases u with
    | zero => exact Or.inr (Or.inl rfl)
    | cons => exact Or.inl .zero
  | cons i a t ia it =>
    cases u with
    | zero => exact Or.inr (Or.inr .zero)
    | cons j b u =>
      by_cases hij : i < j
      · exact Or.inl (.index hij)
      by_cases hji : j < i
      · exact Or.inr (Or.inr (.index hji))
      have he : i=j := le_antisymm (le_of_not_gt hji) (le_of_not_gt hij)
      subst j
      rcases ia b with hab|hab|hab
      · exact Or.inl (.arg hab)
      · subst b
        rcases it u with htu|htu|htu
        · exact Or.inl (.tail htu)
        · subst u; exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (.tail htu))
      · exact Or.inr (Or.inr (.arg hab))

def before : Term I → Term I → Bool
  | .zero,.zero => false
  | .zero,.cons .. => true
  | .cons ..,.zero => false
  | .cons i a t,.cons j b u =>
    if i < j then true else if i≠j then false
    else if before a b then true else if a=b then before t u else false
termination_by a b => sizeOf a + sizeOf b

theorem before_iff (t u : Term I) : before t u=true ↔ LT t u := by
  induction t generalizing u with
  | zero =>
    cases u with
    | zero => simp [before]; intro h; cases h
    | cons => simp [before]; exact .zero
  | cons i a t ia it =>
    cases u with
    | zero => simp [before]; intro h; cases h
    | cons j b u =>
      by_cases hij : i < j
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
              | index h => exact (lt_irrefl _ h).elim
              | arg h => exact False.elim (hab ((ia a).mpr h))
              | tail h => exact h
          · simp [before,hab,eq]
            intro h
            cases h with
            | index h => exact (lt_irrefl _ h).elim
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
def G (i : I) : Term I → List (Term I)
  | .zero => []
  | .cons j a t => (if j < i then [] else a::G i a) ++ G i t

def F (i : I) : Term I → List (Term I)
  | .zero => []
  | .cons j a t => (if j=i then [a] else if i < j then F i a else []) ++ F i t

def O (i : I) (t : Term I) : Prop := ∀ a, a∈G i t → LT a t

def headLE (i : I) (a : Term I) : Term I → Prop
  | .zero => True
  | .cons j b _ => j < i ∨ (j=i ∧ (LT b a ∨ b=a))

def Legal : Term I → Prop
  | .zero => True
  | .cons i a t => Legal a ∧ Legal t ∧ O i a ∧ headLE i a t


#print axioms before_iff
end ClassicalBuchholz.Indexed
