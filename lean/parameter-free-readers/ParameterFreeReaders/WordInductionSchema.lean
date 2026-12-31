import ParameterFreeReaders.DecreasingWords

/-! A first-order-shaped proof of lexicographic induction on
nonincreasing finite words. Unlike the ambient accessibility proof,
this uses only one explicitly displayed alphabet induction instance
for a formula formed from the supplied induction predicate. -/
namespace ParameterFreeReaders.DecreasingWords

variable {A : Type} (r : A → A → Prop)

def Progressive (P : List A → Prop) : Prop :=
  ∀ w, Sorted r w → (∀ z, Sorted r z → Lex r z w → P z) → P w

def GoodPrefix (P : List A → Prop) (u : List A) : Prop :=
  ∀ z, Sorted r z → Lex r z u → P z

/-- The one alphabet induction formula used in the first-order
finite-word proof. No accessibility predicate appears in it. -/
def BoundClosure (P : List A → Prop) (a : A) : Prop :=
  ∀ u, Sorted r (u++[a]) → GoodPrefix r P u →
    ∀ v, Sorted r (u++v) → AllLE r a v → P (u++v)

theorem sortedPrefix {u v : List A} (h : Sorted r (u++v)) : Sorted r u := by
  induction u with
  | nil => trivial
  | cons a u ih =>
    exact ⟨fun b hb => h.1 b (List.mem_append_left _ hb),ih h.2⟩

theorem sortedSuffix {u v : List A} (h : Sorted r (u++v)) : Sorted r v := by
  induction u with
  | nil => exact h
  | cons a u ih => exact ih h.2

/-- The arithmetic decomposition underlying the word-induction
argument. It is purely a finite-list lemma, independent of the
alphabet's well-foundedness. -/
theorem lexAppendSingleton {z u : List A} {a : A} (h : Lex r z (u++[a])) :
    Lex r z u ∨ z=u ∨ ∃ b v, z=u++b::v ∧ r b a := by
  induction u generalizing z with
  | nil =>
    change Lex r z [a] at h
    cases h with
    | «prefix» => exact Or.inr (Or.inl rfl)
    | head h => exact Or.inr (Or.inr ⟨_,_,rfl,h⟩)
    | tail h => cases h
  | cons c u ih =>
    change Lex r z (c::(u++[a])) at h
    cases h with
    | «prefix» => exact Or.inl .prefix
    | head h => exact Or.inl (.head h)
    | tail h =>
      rcases ih h with h|h|⟨b,v,h,hba⟩
      · exact Or.inl (.tail h)
      · exact Or.inr (Or.inl (congrArg (List.cons c) h))
      · exact Or.inr (Or.inr ⟨b,v,congrArg (List.cons c) h,hba⟩)

theorem goodExtend {P : List A → Prop} (hP : Progressive r P)
    {a : A} (hsmall : ∀ b, r b a → BoundClosure r P b)
    {u : List A} (hu : Sorted r (u++[a])) (hg : GoodPrefix r P u) :
    GoodPrefix r P (u++[a]) := by
  intro z hz hzu
  rcases lexAppendSingleton r hzu with h|h|⟨b,v,h,hba⟩
  · exact hg z hz h
  · subst z
    exact hP u (sortedPrefix r hu) hg
  · subst z
    have hs : Sorted r (b::v) := sortedSuffix r hz
    apply hsmall b hba u
    · exact sortedPrefix r (show Sorted r ((u++[b])++v) by simpa [List.append_assoc] using hz)
    · exact hg
    · exact hz
    · intro c hc
      rcases List.mem_cons.mp hc with h|h
      · exact Or.inl h
      · exact hs.1 c h

theorem repeatGood {P : List A → Prop} (hP : Progressive r P)
    {a : A} (hsmall : ∀ b, r b a → BoundClosure r P b)
    {u : List A} (hg : GoodPrefix r P u) :
    ∀ n, Sorted r (u++List.replicate n a) → GoodPrefix r P (u++List.replicate n a) := by
  intro n
  induction n with
  | zero => intro _; simpa using hg
  | succ n ih =>
    have e : u++List.replicate (n+1) a=(u++List.replicate n a)++[a] := by
      rw [List.replicate_succ',List.append_assoc]
    rw [e]
    intro hs
    exact goodExtend r hP hsmall hs (ih (sortedPrefix r hs))

/-- Finite word decomposition with the leading copies of a removed.
This can be realized by a primitive-recursive scan. -/
theorem splitLeading [DecidableEq A] (a : A) (v : List A) :
    ∃ n w, v=List.replicate n a++w ∧ (w=[] ∨ ∃ b rest, w=b::rest ∧ b≠a) := by
  induction v with
  | nil => exact ⟨0,[],rfl,Or.inl rfl⟩
  | cons b v ih =>
    by_cases h : b=a
    · subst b
      obtain ⟨n,w,he,hw⟩ := ih
      exact ⟨n+1,w,by rw [List.replicate_succ,he]; rfl,hw⟩
    · exact ⟨0,b::v,rfl,Or.inr ⟨b,v,rfl,h⟩⟩

theorem boundClosureProgressive [DecidableEq A] {P : List A → Prop}
    (hP : Progressive r P) (a : A)
    (hsmall : ∀ b, r b a → BoundClosure r P b) : BoundClosure r P a := by
  intro u hu hg v hv hb
  obtain ⟨n,w,he,hw⟩ := splitLeading a v
  subst v
  let u' := u++List.replicate n a
  have hs : Sorted r (u'++w) := by
    simpa [u',List.append_assoc] using hv
  have hg' : GoodPrefix r P u' :=
    repeatGood r hP hsmall hg n (sortedPrefix r hs)
  rcases hw with rfl|⟨b,rest,rfl,hne⟩
  · simpa [u'] using hP u' (by simpa using hs) hg'
  · have hba : r b a := by
      rcases hb b (List.mem_append_right _ (by simp)) with h|h
      · exact False.elim (hne h)
      · exact h
    have hw : Sorted r (b::rest) := sortedSuffix r hs
    have hu' : Sorted r (u'++[b]) :=
      sortedPrefix r (show Sorted r ((u'++[b])++rest) by simpa [List.append_assoc] using hs)
    have h' := hsmall b hba u' hu' hg' (b::rest) hs
      (fun c hc => by
        rcases List.mem_cons.mp hc with h|h
        · exact Or.inl h
        · exact hw.1 c h)
    simpa [u',List.append_assoc] using h'

/-- Exact TI extension from the one required alphabet induction
instance. The premise is not a host well-foundedness assertion: it is
the specific first-order-shaped schema instance BoundClosure. -/
theorem lexTIFromOneInstance [DecidableEq A] {P : List A → Prop}
    (hP : Progressive r P)
    (hTI : (∀ a, (∀ b, r b a → BoundClosure r P b) → BoundClosure r P a) →
      ∀ a, BoundClosure r P a) :
    ∀ w, Sorted r w → P w := by
  have h := hTI (boundClosureProgressive r hP)
  intro w hs
  cases w with
  | nil =>
    apply hP [] hs
    intro z hz h
    cases h
  | cons a w =>
    exact h a [] (by simp [Sorted,AllLE]) (fun z hz hl => by cases hl)
      (a::w) hs (fun b hb => by
        rcases List.mem_cons.mp hb with h|h
        · exact Or.inl h
        · exact hs.1 b h)

#print axioms lexTIFromOneInstance

end ParameterFreeReaders.DecreasingWords
