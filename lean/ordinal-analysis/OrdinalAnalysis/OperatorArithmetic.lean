import OrdinalAnalysis.OperatorLists

/-! Ordinary ordinal exponent-word order (weakly descending lists).
The comparison is lexicographic, not length-first. -/
set_option autoImplicit false
namespace OrdinalAnalysis
universe u

namespace RelationalOrder

def ExponentWord (A : RelationalOrder.{u}) :=
  {xs : List A.Carrier // xs.Pairwise (fun a b => ¬ A.lt a b)}

def exponentWords (A : RelationalOrder.{u}) : RelationalOrder.{u} where
  Carrier := ExponentWord A
  lt a b := List.Lex A.lt a.val b.val
  irrefl a := List.lex_irrefl A.irrefl a.val
  trans _ _ _ h k := List.lex_trans (fun h k=>A.trans _ _ _ h k) h k
  total a b := by
    rcases A.lex_total a.val b.val with eq|lt|gt
    · exact Or.inl (Subtype.ext eq)
    · exact Or.inr (Or.inl lt)
    · exact Or.inr (Or.inr gt)

theorem exponentNilAcc (A : RelationalOrder.{u}) :
    Acc A.exponentWords.lt ⟨[],List.Pairwise.nil⟩ := by
  constructor
  intro y h
  exact False.elim (List.not_lex_nil h)

/-- Accessibility of a sorted tail extends across a new head if every
word with strictly smaller head is already accessible. -/
theorem exponentPrependAcc (A : RelationalOrder.{u}) (x : A.Carrier)
    (w : A.ExponentWord) (hw : Acc A.exponentWords.lt w)
    (low : ∀ y, A.lt y x → ∀ ys (h : (y::ys).Pairwise (fun a b=>¬ A.lt a b)),
      Acc A.exponentWords.lt ⟨y::ys,h⟩) :
    ∀ h : (x::w.val).Pairwise (fun a b=>¬ A.lt a b),
      Acc A.exponentWords.lt ⟨x::w.val,h⟩ := by
  induction hw with
  | intro w _ ih =>
    intro h
    constructor
    rintro ⟨ys,hy⟩ hl
    cases ys with
    | nil => exact exponentNilAcc A
    | cons y ys =>
      change List.Lex A.lt (y::ys) (x::w.val) at hl
      cases hl with
      | rel hlt => exact low y hlt ys hy
      | cons hlt =>
        have ht := (List.pairwise_cons.mp hy).2
        exact ih ⟨ys,ht⟩ hlt hy

/-- Direct well-foundedness of Cantor exponent lists for every
well-founded strict linear input order. No rank or cardinal hypothesis. -/
theorem exponentWords_wf {A : RelationalOrder.{u}} (hA : WellFounded A.lt) :
    WellFounded A.exponentWords.lt := by
  have main : ∀ x : A.Carrier, ∀ xs (h : (x::xs).Pairwise (fun a b=>¬ A.lt a b)),
      Acc A.exponentWords.lt ⟨x::xs,h⟩ := by
    intro x
    induction x using hA.induction with
    | h x ih =>
      intro xs
      induction xs with
      | nil =>
        intro h
        exact exponentPrependAcc A x ⟨[],List.Pairwise.nil⟩ (exponentNilAcc A) ih h
      | cons y ys it =>
        intro h
        have tail := (List.pairwise_cons.mp h).2
        have atail : Acc A.exponentWords.lt ⟨y::ys,tail⟩ := by
          rcases A.total x y with eq|bad|lt
          · subst y
            exact it tail
          · exact False.elim ((List.pairwise_cons.mp h).1 y (by simp) bad)
          · exact ih y lt ys tail
        exact exponentPrependAcc A x ⟨y::ys,tail⟩ atail ih h
  constructor
  rintro ⟨xs,h⟩
  cases xs with
  | nil => exact exponentNilAcc A
  | cons x xs => exact main x xs h

def exponentMap {A B : RelationalOrder.{u}} (f : RelationalEmbedding A B) :
    RelationalEmbedding A.exponentWords B.exponentWords where
  embed x := ⟨x.val.map f.embed,List.pairwise_map.mpr
    (x.property.imp (fun h e=>h ((f.exact _ _).mp e)))⟩
  injective _ _ e := Subtype.ext (listMap_inj f (congrArg Subtype.val e))
  exact a b := listMap_lex f a.val b.val

/-- Ordinary two-operand ordered sum. -/
def addition (A B : RelationalOrder.{u}) : RelationalOrder.{u} :=
  indexedSum two (fun i=>if i.down then B else A)

def additionMap {A B C D : RelationalOrder.{u}}
    (f : RelationalEmbedding A C) (g : RelationalEmbedding B D) :
    RelationalEmbedding (addition A B) (addition C D) :=
  indexedMap (fun i => by
    cases h : i.down
    · simpa [h] using f
    · simpa [h] using g)

def additionLeft (A B : RelationalOrder.{u}) : RelationalEmbedding A (addition A B) where
  embed x := ⟨⟨false⟩,x⟩
  injective _ _ e := eq_of_heq (PSigma.mk.inj e).2
  exact := by
    intro a b
    constructor
    · intro h
      cases h with
      | left _ _ h => exact False.elim (two.irrefl _ h)
      | right _ h => exact h
    · exact fun h=>PSigma.Lex.right _ h

def additionRight (A B : RelationalOrder.{u}) : RelationalEmbedding B (addition A B) where
  embed x := ⟨⟨true⟩,x⟩
  injective _ _ e := eq_of_heq (PSigma.mk.inj e).2
  exact := by
    intro a b
    constructor
    · intro h
      cases h with
      | left _ _ h => exact False.elim (two.irrefl _ h)
      | right _ h => exact h
    · exact fun h=>PSigma.Lex.right _ h

theorem addition_wf {A B : RelationalOrder.{u}}
    (hA : WellFounded A.lt) (hB : WellFounded B.lt) :
    WellFounded (addition A B).lt := by
  apply indexedSum_wf two_wf
  intro i
  cases h : i.down <;> simp [*]

/-- Ordinary product A·B: B is the primary coordinate. -/
def multiplication (A B : RelationalOrder.{u}) : RelationalOrder.{u} where
  Carrier := B.Carrier × A.Carrier
  lt := Prod.Lex B.lt A.lt
  irrefl p h := by
    rcases p with ⟨b,a⟩
    cases h with
    | left _ _ h => exact B.irrefl _ h
    | right _ h => exact A.irrefl _ h
  trans := by
    rintro ⟨b,a⟩ ⟨c,d⟩ ⟨e,f⟩ h k
    cases h with
    | left _ _ h =>
      cases k with
      | left _ _ k => exact .left _ _ (B.trans _ _ _ h k)
      | right _ k => exact .left _ _ h
    | right _ h =>
      cases k with
      | left _ _ k => exact .left _ _ k
      | right _ k => exact .right _ (A.trans _ _ _ h k)
  total := by
    rintro ⟨b,a⟩ ⟨c,d⟩
    rcases B.total b c with rfl|h|h
    · rcases A.total a d with rfl|h|h
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (.right _ h))
      · exact Or.inr (Or.inr (.right _ h))
    · exact Or.inr (Or.inl (.left _ _ h))
    · exact Or.inr (Or.inr (.left _ _ h))

def multiplicationMap {A B C D : RelationalOrder.{u}}
    (f : RelationalEmbedding A C) (g : RelationalEmbedding B D) :
    RelationalEmbedding (multiplication A B) (multiplication C D) where
  embed p := ⟨g.embed p.1,f.embed p.2⟩
  injective := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    change (g.embed a,f.embed b) = (g.embed c,f.embed d) at h
    have e := Prod.mk.inj h
    rw [g.injective _ _ e.1,f.injective _ _ e.2]
  exact := by
    rintro ⟨a,b⟩ ⟨c,d⟩
    constructor
    · intro h
      change Prod.Lex D.lt C.lt (g.embed a,f.embed b) (g.embed c,f.embed d) at h
      rw [Prod.lex_def] at h
      rcases h with h | ⟨eq,h⟩
      · exact .left _ _ ((g.exact _ _).mp h)
      · have e := g.injective _ _ eq
        subst c
        exact .right _ ((f.exact _ _).mp h)
    · intro h
      cases h with
      | left _ _ h => exact .left _ _ ((g.exact _ _).mpr h)
      | right _ h => exact .right _ ((f.exact _ _).mpr h)

theorem multiplication_wf {A B : RelationalOrder.{u}}
    (hA : WellFounded A.lt) (hB : WellFounded B.lt) :
    WellFounded (multiplication A B).lt :=
  (Prod.lex ⟨_,hB⟩ ⟨_,hA⟩).wf

end RelationalOrder

namespace OrderFunctor

def exponentWords : OrderFunctor.{u} where
  obj := RelationalOrder.exponentWords
  map := RelationalOrder.exponentMap
  identity _ x := Subtype.ext (List.map_id x.val)
  composition f g x := by
    apply Subtype.ext
    change List.map (g.embed ∘ f.embed) x.val = List.map g.embed (List.map f.embed x.val)
    exact List.map_map.symm

end OrderFunctor
namespace Capability.Operator

def exponentSupports : FiniteSupport (OrderFunctor.exponentWords.{u}) where
  support _ x := x.val
  natural := by intro A B f x y; exact List.mem_map
  range := by
    intro A B f y
    constructor
    · rintro ⟨x,rfl⟩ b hb
      obtain ⟨a,_,e⟩ := List.mem_map.mp hb
      exact ⟨a,e⟩
    · intro h
      obtain ⟨xs,hxs⟩ := (RelationalOrder.listMap_range f y.val).mpr h
      have hs : xs.Pairwise (fun a b=>¬ A.lt a b) := by
        have e := y.property
        rw [← hxs] at e
        exact (List.pairwise_map.mp e).imp (fun h e=>h ((f.exact _ _).mpr e))
      exact ⟨⟨xs,hs⟩,Subtype.ext hxs⟩

def exponentDilator : DilatorSpec (OrderFunctor.exponentWords.{u}) :=
  ⟨exponentSupports,⟨fun _A h=>RelationalOrder.exponentWords_wf h⟩⟩

end Capability.Operator

#print axioms RelationalOrder.addition_wf
#print axioms RelationalOrder.multiplication_wf
#print axioms RelationalOrder.exponentWords_wf
#print axioms Capability.Operator.exponentDilator
end OrdinalAnalysis
