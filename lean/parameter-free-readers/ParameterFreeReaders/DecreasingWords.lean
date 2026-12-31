
import Std

/-! Extension of induction to lexicographic finite decreasing words.
The direction is opposite to the KB order of runtime histories:
proper prefixes are smaller here. -/
namespace ParameterFreeReaders.DecreasingWords

variable {A : Type} (r : A → A → Prop)

inductive Lex : List A → List A → Prop where
  | prefix {a xs} : Lex [] (a::xs)
  | head {a b xs ys} : r a b → Lex (a::xs) (b::ys)
  | tail {a xs ys} : Lex xs ys → Lex (a::xs) (a::ys)

def AllLE (a : A) (xs : List A) : Prop := ∀ b∈xs, b=a ∨ r b a

def Sorted : List A → Prop
  | [] => True
  | a::xs => AllLE r a xs ∧ Sorted xs

def Rel (xs ys : List A) : Prop := Sorted r xs ∧ Lex r xs ys

theorem nilAcc : Acc (Rel r) [] := by
  constructor
  intro x h
  cases h.2

theorem prependAcc {a : A}
    (lower : ∀ b, r b a → ∀ xs, Sorted r (b::xs) → Acc (Rel r) (b::xs))
    {xs : List A} (h : Acc (Rel r) xs) : Acc (Rel r) (a::xs) := by
  induction h with
  | intro xs hp ih =>
    constructor
    intro ys hy
    obtain ⟨hs,hl⟩ := hy
    cases hl with
    | «prefix» => exact nilAcc r
    | head hr => exact lower _ hr _ hs
    | tail hr => exact ih _ ⟨hs.2,hr⟩

theorem boundedAcc {a : A} (ha : Acc r a) :
    ∀ xs, Sorted r xs → AllLE r a xs → Acc (Rel r) xs := by
  induction ha with
  | intro a hr ih =>
    intro xs
    induction xs with
    | nil => intro _ _; exact nilAcc r
    | cons b xs ihxs =>
      intro hs hb
      have hba := hb b (by simp)
      rcases hba with hba|hba
      · subst b
        apply prependAcc r
        · intro b hb ys hsorted
          exact ih b hb (b::ys) hsorted (by
            intro c hc
            rcases List.mem_cons.mp hc with hc|hc
            · exact Or.inl hc
            · exact hsorted.1 c hc)
        · exact ihxs hs.2 (fun c hc => hb c (List.mem_cons_of_mem _ hc))
      · apply ih b hba (b::xs) hs
        intro c hc
        rcases List.mem_cons.mp hc with hc|hc
        · exact Or.inl hc
        · exact hs.1 c hc

theorem wellFounded (h : WellFounded r) :
    WellFounded (fun x y : {xs : List A // Sorted r xs} => Lex r x.val y.val) := by
  have lift (xs : List A) (hacc : Acc (Rel r) xs) :
      ∀ hs : Sorted r xs,
      Acc (fun x y : {ys : List A // Sorted r ys} => Lex r x.val y.val) (⟨xs,hs⟩) := by
    induction hacc with
    | intro xs hp ih =>
      intro hs
      constructor
      intro y hy
      exact ih y.val ⟨y.property,hy⟩ y.property
  constructor
  intro x
  obtain ⟨xs,hs⟩ := x
  cases xs with
  | nil => exact lift [] (nilAcc r) hs
  | cons a xs =>
    refine lift (a::xs) (boundedAcc r (h.apply a) _ hs ?_) hs
    · intro b hb
      rcases List.mem_cons.mp hb with hb|hb
      · exact Or.inl hb
      · exact hs.1 b hb

#print axioms boundedAcc
#print axioms wellFounded

end ParameterFreeReaders.DecreasingWords

