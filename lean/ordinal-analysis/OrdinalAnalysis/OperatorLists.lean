import OrdinalAnalysis.OperatorClosure
import Std

/-! The length-first lexicographic finite increasing-list predilator.
Used for clock-history incidence lists (Article 4, Section 7). -/
set_option autoImplicit false
namespace OrdinalAnalysis
universe u

namespace RelationalOrder

theorem lex_total (A : RelationalOrder.{u}) (xs ys : List A.Carrier) :
    xs = ys ∨ List.Lex A.lt xs ys ∨ List.Lex A.lt ys xs := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact Or.inl rfl
    | cons b ys => exact Or.inr (Or.inl .nil)
  | cons a xs ih =>
    cases ys with
    | nil => exact Or.inr (Or.inr .nil)
    | cons b ys =>
      rcases A.total a b with e | h | h
      · subst b
        rcases ih ys with rfl | h | h
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (.cons h))
        · exact Or.inr (Or.inr (.cons h))
      · exact Or.inr (Or.inl (.rel h))
      · exact Or.inr (Or.inr (.rel h))

def lengthLex (A : RelationalOrder.{u}) : RelationalOrder.{u} where
  Carrier := List A.Carrier
  lt xs ys := xs.length < ys.length ∨ xs.length = ys.length ∧ List.Lex A.lt xs ys
  irrefl := by
    intro xs h
    rcases h with e | ⟨_,e⟩
    · exact Nat.lt_irrefl _ e
    · exact List.lex_irrefl A.irrefl _ e
  trans := by
    intro xs ys zs h k
    rcases h with e | ⟨e,h⟩ <;> rcases k with d | ⟨d,k⟩
    · exact Or.inl (Nat.lt_trans e d)
    · exact Or.inl (d ▸ e)
    · exact Or.inl (e ▸ d)
    · exact Or.inr ⟨e.trans d,List.lex_trans (fun h k => A.trans _ _ _ h k) h k⟩
  total := by
    intro xs ys
    rcases Nat.lt_trichotomy xs.length ys.length with h|h|h
    · exact Or.inr (Or.inl (Or.inl h))
    · rcases A.lex_total xs ys with e|e|e
      · exact Or.inl e
      · exact Or.inr (Or.inl (Or.inr ⟨h,e⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨h.symm,e⟩))
    · exact Or.inr (Or.inr (Or.inl h))

/-- Fixed-length lexicographic products are well-founded by induction on
length, using the ordinary dependent pair lexicographic relation. -/
theorem fixedLex_wf {A : RelationalOrder.{u}} (hA : WellFounded A.lt) (n : Nat) :
    WellFounded (fun xs ys : {l : List A.Carrier // l.length=n} => List.Lex A.lt xs.val ys.val) := by
  induction n with
  | zero =>
    constructor
    rintro ⟨xs,hx⟩
    have hx' : xs = [] := List.length_eq_zero_iff.mp hx
    subst xs
    constructor
    intro y h
    exact False.elim (List.not_lex_nil h)
  | succ n ih =>
    let cut : {l : List A.Carrier // l.length=n+1} →
        A.Carrier × {l : List A.Carrier // l.length=n} :=
      fun ⟨xs,h⟩ =>
        match xs with
        | [] => False.elim (Nat.noConfusion h)
        | a::as => ⟨a,⟨as, Nat.succ.inj h⟩⟩
    apply Subrelation.wf (r := InvImage (Prod.Lex A.lt
      (fun xs ys : {l : List A.Carrier // l.length=n} => List.Lex A.lt xs.val ys.val)) cut) ?_
      (InvImage.wf cut (Prod.lex ⟨A.lt,hA⟩ ⟨_,ih⟩).wf)
    rintro ⟨xs,hx⟩ ⟨ys,hy⟩ h
    cases xs with
    | nil => contradiction
    | cons a as =>
      cases ys with
      | nil => contradiction
      | cons b bs =>
        cases h with
        | rel h => exact .left _ _ h
        | cons h => exact .right _ h

theorem lengthLex_wf {A : RelationalOrder.{u}} (hA : WellFounded A.lt) :
    WellFounded A.lengthLex.lt := by
  let cut : List A.Carrier → PSigma (fun n : Nat => {l : List A.Carrier // l.length=n}) :=
    fun l => ⟨l.length,⟨l,rfl⟩⟩
  apply Subrelation.wf (r := InvImage (PSigma.Lex (· < ·)
    (fun n xs ys => List.Lex A.lt xs.val ys.val)) cut) ?_
    (InvImage.wf cut (PSigma.lex ⟨_,Nat.lt_wfRel.wf⟩
      (fun n => ⟨_,fixedLex_wf hA n⟩)).wf)
  intro xs ys h
  rcases h with h | ⟨h,k⟩
  · exact .left _ _ h
  · change PSigma.Lex _ _ (cut xs) (cut ys)
    have aux (l : List A.Carrier) (n : Nat) (e : l.length=n) :
        cut l = ⟨n,⟨l,e⟩⟩ := by
      subst n
      rfl
    have he : cut xs = ⟨ys.length,⟨xs,h⟩⟩ := aux xs ys.length h
    rw [he]
    exact .right _ k

theorem listMap_lex {A B : RelationalOrder.{u}} (f : RelationalEmbedding A B)
    (xs ys : List A.Carrier) :
    List.Lex B.lt (xs.map f.embed) (ys.map f.embed) ↔ List.Lex A.lt xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp
  | cons a xs ih =>
    cases ys with
    | nil => simp
    | cons b ys =>
      simp only [List.map_cons,List.cons_lex_cons_iff, f.exact,ih]
      constructor
      · rintro (h|⟨h,k⟩)
        · exact Or.inl h
        · exact Or.inr ⟨f.injective _ _ h,k⟩
      · rintro (h|⟨rfl,k⟩)
        · exact Or.inl h
        · exact Or.inr ⟨rfl,k⟩

theorem listMap_inj {A B : RelationalOrder.{u}} (f : RelationalEmbedding A B)
    {xs ys : List A.Carrier} (h : xs.map f.embed = ys.map f.embed) : xs=ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons a xs ih =>
    cases ys with
    | nil => simp at h
    | cons b ys =>
      simp only [List.map_cons,List.cons.injEq] at h
      rw [f.injective _ _ h.1,ih h.2]

def listMap {A B : RelationalOrder.{u}} (f : RelationalEmbedding A B) :
    RelationalEmbedding A.lengthLex B.lengthLex where
  embed xs := xs.map f.embed
  injective _ _ := listMap_inj f
  exact := by
    intro a b
    change List A.Carrier at a b
    change ((a.map f.embed).length < (b.map f.embed).length ∨
      (a.map f.embed).length = (b.map f.embed).length ∧ List.Lex B.lt (a.map f.embed) (b.map f.embed)) ↔
      (a.length < b.length ∨ a.length=b.length ∧ List.Lex A.lt a b)
    rw [List.length_map,List.length_map,listMap_lex]

/-- Pull a finite list back along an embedding if all its entries have
preimages. This is the exact image condition, not a cardinality bound. -/
theorem listMap_range {A B : RelationalOrder.{u}} (f : RelationalEmbedding A B)
    (ys : List B.Carrier) : (∃ xs : List A.Carrier, xs.map f.embed = ys) ↔
      ∀ y ∈ ys, ∃ x, f.embed x = y := by
  constructor
  · rintro ⟨xs,rfl⟩ y h
    obtain ⟨x,_,eq⟩ := List.mem_map.mp h
    exact ⟨x,eq⟩
  · intro h
    induction ys with
    | nil => exact ⟨[],rfl⟩
    | cons y ys ih =>
      obtain ⟨x,hx⟩ := h y (by simp)
      obtain ⟨xs,hs⟩ := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
      exact ⟨x::xs,by simp [hx,hs]⟩

end RelationalOrder

namespace OrderFunctor

def allLists : OrderFunctor.{u} where
  obj := RelationalOrder.lengthLex
  map := RelationalOrder.listMap
  identity := by intro A xs; exact List.map_id xs
  composition := by
    intro A B C f g xs
    change List.map (g.embed ∘ f.embed) xs = List.map g.embed (List.map f.embed xs)
    exact List.map_map.symm

def increasingLists : OrderFunctor.{u} where
  obj A := A.lengthLex.suborder (fun xs => xs.Pairwise A.lt)
  map f :=
    { embed := fun ⟨xs,h⟩ => ⟨xs.map f.embed,List.pairwise_map.mpr (h.imp (fun h => (f.exact _ _).mpr h))⟩
      injective := fun a b h => Subtype.ext (RelationalOrder.listMap_inj f (congrArg Subtype.val h))
      exact := fun a b => (RelationalOrder.listMap f).exact a.val b.val }
  identity := by
    intro A x
    apply Subtype.ext
    exact List.map_id x.val
  composition := by
    intro A B C f g x
    apply Subtype.ext
    change List.map (g.embed ∘ f.embed) x.val = List.map g.embed (List.map f.embed x.val)
    exact List.map_map.symm

end OrderFunctor

namespace Capability.Operator

def allListSupports : FiniteSupport (OrderFunctor.allLists.{u}) where
  support _ xs := xs
  natural := by
    intro A B f x b
    exact List.mem_map
  range := by
    intro A B f y
    exact RelationalOrder.listMap_range f y

def increasingListSupports : FiniteSupport (OrderFunctor.increasingLists.{u}) where
  support _ x := x.val
  natural := by
    intro A B f x b
    exact List.mem_map
  range := by
    intro A B f y
    constructor
    · rintro ⟨x,rfl⟩ b hb
      obtain ⟨a,_,eq⟩ := List.mem_map.mp hb
      exact ⟨a,eq⟩
    · intro h
      obtain ⟨xs,hxs⟩ := (RelationalOrder.listMap_range f y.val).mpr h
      have hs : xs.Pairwise A.lt := by
        have e := y.property
        rw [← hxs] at e
        exact (List.pairwise_map.mp e).imp (fun h => (f.exact _ _).mp h)
      exact ⟨⟨xs,hs⟩,Subtype.ext hxs⟩

def increasingListDilator : DilatorSpec (OrderFunctor.increasingLists.{u}) :=
  ⟨increasingListSupports,⟨fun _A hA => InvImage.wf Subtype.val (RelationalOrder.lengthLex_wf hA)⟩⟩

end Capability.Operator
end OrdinalAnalysis

#print axioms OrdinalAnalysis.RelationalOrder.lengthLex_wf
#print axioms OrdinalAnalysis.Capability.Operator.increasingListDilator
