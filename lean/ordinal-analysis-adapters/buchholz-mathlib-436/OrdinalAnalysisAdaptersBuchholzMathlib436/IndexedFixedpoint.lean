import OrdinalAnalysisAdaptersBuchholzMathlib436.IndexedSyntax
set_option autoImplicit false
namespace ClassicalBuchholz.Indexed
variable {I : Type} [LinearOrder I]

abbrev Principal (I : Type) := I × Term I

def principalWord (p : Principal I) : Term I := D p.1 p.2

def split : Term I → List (Principal I)
  | .zero => []
  | .cons i a t => (i,a)::split t

def join : List (Principal I) → Term I
  | [] => .zero
  | (i,a)::t => .cons i a (join t)

omit [LinearOrder I] in
theorem split_join (l : List (Principal I)) : split (join l)=l := by
  induction l with
  | nil => rfl
  | cons p l ih => obtain ⟨i,a⟩ := p; simp [split,join,ih]

omit [LinearOrder I] in
theorem join_split (t : Term I) : join (split t)=t := by
  induction t with
  | zero => rfl
  | cons i a t ia it => simp [split,join,it]

def principalLT (p q : Principal I) : Prop := p.1 < q.1 ∨ (p.1=q.1 ∧ LT p.2 q.2)

theorem principalLT_exact (p q : Principal I) :
    principalLT p q ↔ LT (principalWord p) (principalWord q) := by
  obtain ⟨i,a⟩ := p
  obtain ⟨j,b⟩ := q
  constructor
  · rintro (h|⟨h,h'⟩)
    · exact .index h
    · change i=j at h; subst j; exact .arg h'
  · intro h
    cases h with
    | index h => exact Or.inl h
    | arg h => exact Or.inr ⟨rfl,h⟩
    | tail h => cases h

theorem join_lex (a b : List (Principal I)) :
    List.Lex principalLT a b ↔ LT (join a) (join b) := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => constructor <;> intro h <;> cases h
    | cons p b =>
      obtain ⟨j,c⟩ := p
      exact ⟨fun _=>.zero,fun _=>.nil⟩
  | cons p a ih =>
    obtain ⟨i,c⟩ := p
    cases b with
    | nil => constructor <;> intro h <;> cases h
    | cons q b =>
      obtain ⟨j,d⟩ := q
      constructor
      · intro h
        cases h with
        | rel h =>
          rcases h with h|⟨e,h⟩
          · exact .index h
          · change i=j at e
            subst j
            exact .arg h
        | cons h => exact .tail ((ih b).mp h)
      · intro h
        change LT (.cons i c (join a)) (.cons j d (join b)) at h
        cases h with
        | index h => exact .rel (Or.inl h)
        | arg h => exact .rel (Or.inr ⟨rfl,h⟩)
        | tail h => exact .cons ((ih b).mpr h)

def principalLegal (p : Principal I) : Prop := Legal p.2 ∧ O p.1 p.2

theorem principalLegal_exact (p : Principal I) : principalLegal p ↔ Legal (principalWord p) := by
  obtain ⟨i,a⟩ := p
  simp [principalLegal,principalWord,D,Legal,headLE]

def listLegal : List (Principal I) → Prop
  | [] => True
  | p::[] => principalLegal p
  | p::q::l => principalLegal p ∧ ¬principalLT p q ∧ listLegal (q::l)

theorem listLegal_join (l : List (Principal I)) : listLegal l ↔ Legal (join l) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨i,a⟩ := p
    cases l with
    | nil => simp [listLegal,join,Legal,principalLegal,headLE]
    | cons q l =>
      obtain ⟨j,b⟩ := q
      change (principalLegal (i,a) ∧ ¬principalLT (i,a) (j,b) ∧ listLegal ((j,b)::l)) ↔ _
      rw [ih]
      simp only [join,Legal,principalLegal,principalLT,headLE]
      constructor
      · rintro ⟨⟨ha,ho⟩,h,ht⟩
        refine ⟨ha,ht,ho,?_⟩
        by_cases hj : j < i
        · exact Or.inl hj
        · have e : j=i := le_antisymm (le_of_not_gt fun hlt => h (Or.inl hlt)) (le_of_not_gt hj)
          subst j
          right
          refine ⟨rfl,?_⟩
          rcases trichotomy b a with hl|he|hg
          · exact Or.inl hl
          · exact Or.inr he
          · exact False.elim (h (Or.inr ⟨rfl,hg⟩))
      · rintro ⟨ha,ht,ho,hh⟩
        refine ⟨⟨ha,ho⟩,?_,ht⟩
        intro h
        rcases hh with hj|⟨rfl,hj⟩
        · rcases h with h|⟨e,_⟩
          · exact (lt_asymm hj h)
          · exact (ne_of_lt hj) e.symm
        · rcases h with h|⟨_,h⟩
          · exact lt_irrefl _ h
          · rcases hj with hj|rfl
            · exact (irrefl _ (trans hj h))
            · exact irrefl _ h

/-- Finite immediate argument support of each principal. -/
def support (p : Principal I) : List (Principal I) := split p.2

def nodes : Term I → Nat
  | .zero => 1
  | .cons _ a t => 1 + nodes a + nodes t

omit [LinearOrder I] in
theorem nodes_pos (t : Term I) : 0 < nodes t := by
  cases t <;> simp [nodes]

omit [LinearOrder I] in
theorem support_smaller (p q : Principal I) (h : q∈support p) :
    nodes (principalWord q)<nodes (principalWord p) := by
  have aux : ∀ t : Term I, q∈split t → nodes (principalWord q)≤nodes t := by
    intro t
    induction t with
    | zero => simp [split]
    | cons i a t ia it =>
      intro h
      simp only [split,List.mem_cons] at h
      rcases h with rfl|h
      · have := nodes_pos t
        simp [principalWord,D,nodes] at *; omega
      · have := it h
        simp [nodes] at *; omega
  obtain ⟨i,a⟩ := p
  have := aux a h
  simp [principalWord,D,nodes] at *; omega

omit [LinearOrder I] in
theorem support_wf : WellFounded (fun q p : Principal I => q∈support p) :=
  (measure (fun p => nodes (principalWord p))).wf.mono (fun _ _ h => support_smaller _ _ h)

/-- Recursive generator contribution on one support principal, defined by the
same size-bounded recursion as the fixedpoint generator. -/
def genP (j : I) (p : Principal I) : List (Term I) :=
  if p.1 < j then [] else p.2 :: (support p).attach.flatMap (fun q => genP j q.val)
termination_by nodes (principalWord p)
decreasing_by exact support_smaller p q.val q.property

def genW (j : I) (a : List (Principal I)) : List (Term I) := a.flatMap (genP j)

theorem genW_exact (j : I) (t : Term I) : genW j (split t)=G j t := by
  induction t with
  | zero => rfl
  | cons i a t ia it =>
    simp only [genW,split,List.flatMap_cons] at *
    rw [genP]
    have aux : ((support (i,a)).attach.flatMap fun q => genP j q.val) =
        (split a).flatMap (genP j) := by
      rw [←List.flatMap_map]
      simp only [support,List.attach_map_subtype_val]
    rw [aux,ia,it]
    rfl

/-- The exact support-image test on the ordered alphabet: the principal
constructor has precisely the admissible generator range. -/
theorem range_test (j : I) (a : List (Principal I)) (ha : listLegal a) :
    (∃ p : Principal I, principalLegal p ∧ p.1=j ∧ support p=a) ↔
      ∀ t∈genW j a, LT t (join a) := by
  have he := genW_exact j (join a)
  rw [split_join] at he
  rw [he]
  constructor
  · rintro ⟨⟨i,t⟩,h,hi,hs⟩
    change i=j at hi
    subst i
    have ht : t=join a := by rw [←hs]; exact (join_split t).symm
    subst t
    exact h.2
  · intro h
    exact ⟨(j,join a),⟨(listLegal_join a).1 ha,h⟩,rfl,split_join a⟩

#print axioms principalLT_exact
#print axioms join_lex
#print axioms listLegal_join
#print axioms support_wf
#print axioms genW_exact
#print axioms range_test
end ClassicalBuchholz.Indexed
