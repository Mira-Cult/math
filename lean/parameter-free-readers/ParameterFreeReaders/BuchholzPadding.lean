import ParameterFreeReaders.BuchholzFiniteUnion

/-! Normalized addition by a single principal and the generator-padding
operation used in the relative Buchholz/Bachmann–Howard comparison. -/
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz

theorem D_lt_iff {i j : Nat} {a b : Term} :
    LT (D i a) (D j b) ↔ PBefore (i,a) (j,b) := by
  constructor
  · intro h
    cases h with
    | index e => exact Or.inl e
    | arg e => exact Or.inr ⟨rfl,e⟩
    | tail e => cases e
  · intro h
    rcases h with h|⟨rfl,h⟩
    · exact .index h
    · exact .arg h

theorem headLE_iff {i j : Nat} {a b t : Term} :
    headLE i a (.cons j b t) ↔ (j,b)=(i,a) ∨ PBefore (j,b) (i,a) := by
  constructor
  · intro h
    rcases h with h|⟨rfl,h|h⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨rfl,h⟩)
    · cases h; exact Or.inl rfl
  · rintro (h|h)
    · cases h
      exact Or.inr ⟨rfl,Or.inr rfl⟩
    · rcases h with h|⟨rfl,h⟩
      · exact Or.inl h
      · exact Or.inr ⟨rfl,Or.inl h⟩

theorem headLE_of_not_before {i j : Nat} {a b t : Term}
    (h : ¬LT (D i a) (D j b)) : headLE i a (.cons j b t) := by
  rw [headLE_iff]
  rcases trichotomy (D i a) (D j b) with hlt|he|hgt
  · contradiction
  · left
    cases he
    rfl
  · exact Or.inr (D_lt_iff.mp hgt)

def appendPrincipal (i : Nat) (a : Term) : Term→Term
  | .zero => D i a
  | .cons j b t =>
    if before (D j b) (D i a) then D i a
    else .cons j b (appendPrincipal i a t)

theorem appendPrincipal_gt (i : Nat) (a t : Term) : LT t (appendPrincipal i a t) := by
  induction t with
  | zero => exact .zero
  | cons j b t ib it =>
    simp only [appendPrincipal]
    split
    · rename_i h
      rcases D_lt_iff.mp ((before_iff _ _).mp h) with hj|⟨rfl,hb⟩
      · exact .index hj
      · exact .arg hb
    · exact .tail it

theorem appendPrincipal_preserves_headLE {j : Nat} {b t : Term}
    (h : headLE j b t) {i : Nat} {a : Term}
    (hp : ¬ LT (D j b) (D i a)) :
    headLE j b (appendPrincipal i a t) := by
  cases t with
  | zero => exact headLE_of_not_before hp
  | cons k c t =>
    simp only [appendPrincipal]
    split
    · exact headLE_of_not_before hp
    · exact h

theorem appendPrincipal_legal (i : Nat) (a t : Term)
    (hp : Legal (D i a)) (ht : Legal t) : Legal (appendPrincipal i a t) := by
  induction t with
  | zero => exact hp
  | cons j b t ib it =>
    simp only [appendPrincipal]
    split
    · exact hp
    · rename_i h
      have hn : ¬ LT (D j b) (D i a) :=
        fun e=>h ((before_iff _ _).mpr e)
      exact ⟨ht.1,it ht.2.1,ht.2.2.1,
        appendPrincipal_preserves_headLE ht.2.2.2 hn⟩

theorem appendPrincipal_generators (j i : Nat) (a t : Term) :
    ∀ q, q∈G j (appendPrincipal i a t) → q∈G j t ∨ q∈G j (D i a) := by
  induction t with
  | zero => intro q h; exact Or.inr h
  | cons k b t ib it =>
    intro q h
    simp only [appendPrincipal] at h
    split at h
    · exact Or.inr h
    · simp only [G,List.mem_append] at h ⊢
      rcases h with h|h
      · exact Or.inl (Or.inl h)
      · rcases it q h with h|h
        · exact Or.inl (Or.inr h)
        · exact Or.inr (by simpa [G,D] using h)

/-- The appended principal is a member of the output word; all other
retained principal letters were already present in the left argument. -/
theorem appendPrincipal_letters (i : Nat) (a t : Term) :
    (i,a)∈letters (appendPrincipal i a t) ∧
      ∀ p∈letters (appendPrincipal i a t), p=(i,a) ∨ p∈letters t := by
  induction t with
  | zero => simp [appendPrincipal,D,letters]
  | cons j b t ib it =>
    simp only [appendPrincipal]
    split
    · simp [D,letters]
    · constructor
      · exact List.mem_cons_of_mem _ it.1
      · intro p hx
        rcases List.mem_cons.mp hx with h|h
        · exact Or.inr (by simp [letters,h])
        · rcases it.2 p h with h|h
          · exact Or.inl h
          · exact Or.inr (by simp [letters,h])

/-- Adding a smaller principal cannot reach a target word whose every
principal is at least a strictly larger principal. -/
theorem appendPrincipal_below {i j : Nat} {a b t u : Term}
    (hij : PBefore (i,a) (j,b)) (ht : LT t u)
    (hu : ∀ p∈letters u, p=(j,b) ∨ PBefore (j,b) p) :
    LT (appendPrincipal i a t) u := by
  induction ht with
  | zero =>
    rename_i k c v
    have hhead := hu (k,c) (by simp [letters])
    have lt : PBefore (i,a) (k,c) := by
      rcases hhead with e|e
      · rw [e]; exact hij
      · exact pTrans hij e
    rcases lt with e|⟨rfl,e⟩
    · exact .index e
    · exact .arg e
  | @index k l c d t u h =>
    simp only [appendPrincipal]
    split
    · have hhead := hu (l,d) (by simp [letters])
      have lt : PBefore (i,a) (l,d) := by
        rcases hhead with e|e
        · rw [e]; exact hij
        · exact pTrans hij e
      rcases lt with e|⟨rfl,e⟩
      · exact .index e
      · exact .arg e
    · exact .index h
  | @arg k c d t u h ih =>
    simp only [appendPrincipal]
    split
    · have hhead := hu (k,d) (by simp [letters])
      have lt : PBefore (i,a) (k,d) := by
        rcases hhead with e|e
        · rw [e]; exact hij
        · exact pTrans hij e
      rcases lt with e|⟨rfl,e⟩
      · exact .index e
      · exact .arg e
    · exact .arg h
  | @tail k c t u h ih =>
    simp only [appendPrincipal]
    split
    · have hhead := hu (k,c) (by simp [letters])
      have lt : PBefore (i,a) (k,c) := by
        rcases hhead with e|e
        · rw [e]; exact hij
        · exact pTrans hij e
      rcases lt with e|⟨rfl,e⟩
      · exact .index e
      · exact .arg e
    · exact .tail (ih (fun p hp=>hu p (by simp [letters,hp])))

theorem appendPrincipal_lower_letters (i : Nat) (a t : Term) :
    ∀ p∈letters (appendPrincipal i a t), p=(i,a) ∨ PBefore (i,a) p := by
  induction t with
  | zero => simp [appendPrincipal,D,letters]
  | cons j b t ib it =>
    simp only [appendPrincipal]
    split
    · simp [D,letters]
    · rename_i h
      intro p hx
      rcases List.mem_cons.mp hx with h'|h'
      · rw [h']
        rcases trichotomy (D i a) (D j b) with e|e|e
        · exact Or.inr (D_lt_iff.mp e)
        · cases e; exact Or.inl rfl
        · exact False.elim (h ((before_iff _ _).mpr e))
      · exact it p h'

def maxWord (xs : List Term) : Term :=
  xs.foldr (fun t u=>if before u t then t else u) .zero

theorem maxWord_mem (xs : List Term) : maxWord xs=.zero ∨ maxWord xs∈xs := by
  induction xs with
  | nil => simp [maxWord]
  | cons x xs ih =>
    simp only [maxWord,List.foldr_cons]
    split
    · exact Or.inr (by simp)
    · change maxWord xs = .zero ∨ maxWord xs∈x::xs
      rcases ih with h|h
      · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)

theorem maxWord_bounds (xs : List Term) : ∀ q∈xs, q=maxWord xs ∨ LT q (maxWord xs) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    intro q hq
    simp only [List.mem_cons] at hq
    change q=(if before (maxWord xs) x then x else maxWord xs) ∨
      LT q (if before (maxWord xs) x then x else maxWord xs)
    split
    · rename_i h
      rcases hq with rfl|hq
      · exact Or.inl rfl
      · rcases ih q hq with e|e
        · rw [e]; exact Or.inr ((before_iff _ _).mp h)
        · exact Or.inr (trans e ((before_iff _ _).mp h))
    · rename_i h
      rcases hq with rfl|hq
      · rcases trichotomy q (maxWord xs) with e|e|e
        · exact Or.inr e
        · exact Or.inl e
        · exact False.elim (h ((before_iff _ _).mpr e))
      · exact ih q hq

theorem maxWord_legal (xs : List Term) (h : ∀ q∈xs, Legal q) : Legal (maxWord xs) := by
  rcases maxWord_mem xs with e|e
  · rw [e]; trivial
  · exact h _ e

#print axioms appendPrincipal_gt
#print axioms appendPrincipal_legal
#print axioms appendPrincipal_generators
#print axioms appendPrincipal_below
#print axioms appendPrincipal_lower_letters
#print axioms maxWord_bounds
end ParameterFreeReaders.Buchholz
