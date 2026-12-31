import OrdinalAnalysis.OperatorLists

/-! Decorated histories for a fixed digit language: the only admission
condition is acceptance of the list of lengths. The comparison is the
extension-first lexicographic order. No typed proof roster is involved. -/
set_option autoImplicit false
namespace OrdinalAnalysis
universe u

namespace RelationalOrder

def extensionLex (A : RelationalOrder.{u}) : List A.Carrier → List A.Carrier → Prop
  | [], _ => False
  | _::_, [] => True
  | a::xs,b::ys => A.lt a b ∨ a=b ∧ extensionLex A xs ys

theorem extensionLex_irrefl (A : RelationalOrder.{u}) (xs : List A.Carrier) :
    ¬ extensionLex A xs xs := by
  induction xs with
  | nil => exact id
  | cons a xs ih =>
    intro h
    rcases h with h|⟨_,h⟩
    · exact A.irrefl _ h
    · exact ih h

theorem extensionLex_trans (A : RelationalOrder.{u}) (xs ys zs : List A.Carrier)
    (h : extensionLex A xs ys) (k : extensionLex A ys zs) :
    extensionLex A xs zs := by
  induction xs generalizing ys zs with
  | nil => exact False.elim h
  | cons a xs ih =>
    cases ys with
    | nil => exact False.elim k
    | cons b ys =>
      cases zs with
      | nil => exact True.intro
      | cons c zs =>
        rcases h with h|⟨rfl,h⟩ <;> rcases k with k|⟨rfl,k⟩
        · exact Or.inl (A.trans _ _ _ h k)
        · exact Or.inl h
        · exact Or.inl k
        · exact Or.inr ⟨rfl,ih _ _ h k⟩

theorem extensionLex_total (A : RelationalOrder.{u}) (xs ys : List A.Carrier) :
    xs=ys ∨ extensionLex A xs ys ∨ extensionLex A ys xs := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact Or.inl rfl
    | cons b ys => exact Or.inr (Or.inr True.intro)
  | cons a xs ih =>
    cases ys with
    | nil => exact Or.inr (Or.inl True.intro)
    | cons b ys =>
      rcases A.total a b with rfl|h|h
      · rcases ih ys with rfl|h|h
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (Or.inr ⟨rfl,h⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨rfl,h⟩))
      · exact Or.inr (Or.inl (Or.inl h))
      · exact Or.inr (Or.inr (Or.inl h))

def historyLex (A : RelationalOrder.{u}) : RelationalOrder.{u} where
  Carrier := List A.Carrier
  lt := extensionLex A
  irrefl := extensionLex_irrefl A
  trans := extensionLex_trans A
  total := extensionLex_total A

theorem extensionLex_map {A B : RelationalOrder.{u}} (f : RelationalEmbedding A B)
    (xs ys : List A.Carrier) :
    extensionLex B (xs.map f.embed) (ys.map f.embed) ↔ extensionLex A xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons a xs ih =>
    cases ys with
    | nil => rfl
    | cons b ys =>
      simp only [List.map_cons,extensionLex, f.exact, ih]
      constructor
      · rintro (h|⟨e,h⟩)
        · exact Or.inl h
        · exact Or.inr ⟨f.injective _ _ e,h⟩
      · rintro (h|⟨rfl,h⟩)
        · exact Or.inl h
        · exact Or.inr ⟨rfl,h⟩

end RelationalOrder

namespace DecoratedHistory

abbrev Alphabet (A : RelationalOrder.{u}) := (OrderFunctor.increasingLists.obj A).Carrier
abbrev Word (A : RelationalOrder.{u}) := List (Alphabet A)

def digits {A : RelationalOrder.{u}} (w : Word A) : List Nat :=
  w.map (fun a => a.val.length)

def support {A : RelationalOrder.{u}} (w : Word A) : List A.Carrier :=
  w.flatMap Subtype.val

def action {A B : RelationalOrder.{u}} (f : RelationalEmbedding A B) (w : Word A) : Word B :=
  w.map (OrderFunctor.increasingLists.map f).embed

theorem action_digits {A B : RelationalOrder.{u}} (f : RelationalEmbedding A B)
    (w : Word A) : digits (action f w) = digits w := by
  simp only [digits,action,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro a _
  exact List.length_map f.embed

def language (P : List Nat → Prop) : OrderFunctor.{u} where
  obj A := (RelationalOrder.historyLex (OrderFunctor.increasingLists.obj A)).suborder
    (fun w => P (digits w))
  map f :=
    { embed := fun ⟨w,h⟩ => ⟨action f w,Eq.mpr (congrArg P (action_digits f w)) h⟩
      injective := fun a b h => Subtype.ext
        (RelationalOrder.listMap_inj (OrderFunctor.increasingLists.map f) (congrArg Subtype.val h))
      exact := fun a b => RelationalOrder.extensionLex_map (OrderFunctor.increasingLists.map f) a.val b.val }
  identity := by
    intro A x
    apply Subtype.ext
    change action (RelationalEmbedding.id A) x.val = x.val
    induction x.val with
    | nil => rfl
    | cons a w ih =>
      simp only [action,List.map_cons,OrderFunctor.increasingLists.identity]
      exact congrArg (List.cons a) ih
  composition := by
    intro A B C f g x
    apply Subtype.ext
    change action (RelationalEmbedding.comp f g) x.val = action g (action f x.val)
    induction x.val with
    | nil => rfl
    | cons a w ih =>
      simp only [action,List.map_cons,OrderFunctor.increasingLists.composition]
      exact congrArg (List.cons _) ih

def finiteSupports (P : List Nat → Prop) : Capability.Operator.FiniteSupport (language.{u} P) where
  support _ w := support w.val
  natural := by
    intro A B f x b
    change b ∈ support (action f x.val) ↔ ∃ a, a ∈ support x.val ∧ f.embed a = b
    constructor
    · intro h
      obtain ⟨l,hl,h⟩ := List.mem_flatMap.mp h
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hl
      obtain ⟨u,hu,e⟩ := (Capability.Operator.increasingListSupports.natural f a b).mp h
      exact ⟨u,List.mem_flatMap.mpr ⟨a,ha,hu⟩,e⟩
    · rintro ⟨u,hu,e⟩
      obtain ⟨a,ha,hu⟩ := List.mem_flatMap.mp hu
      exact List.mem_flatMap.mpr ⟨_,List.mem_map.mpr ⟨a,ha,rfl⟩,
        (Capability.Operator.increasingListSupports.natural f a b).mpr ⟨u,hu,e⟩⟩
  range := by
    intro A B f y
    constructor
    · rintro ⟨x,rfl⟩ b hb
      change b ∈ support (action f x.val) at hb
      obtain ⟨l,hl,hb⟩ := List.mem_flatMap.mp hb
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hl
      obtain ⟨z,_,e⟩ := (Capability.Operator.increasingListSupports.natural f a b).mp hb
      exact ⟨z,e⟩
    · intro h
      let ys : Word B := y.val
      have h' : ∀ a ∈ ys, ∃ b, (OrderFunctor.increasingLists.map f).embed b = a := by
        intro a ha
        exact (Capability.Operator.increasingListSupports.range f a).mpr
          (fun b hb => h b (List.mem_flatMap.mpr ⟨a,ha,hb⟩))
      obtain ⟨w,hw⟩ := (RelationalOrder.listMap_range (OrderFunctor.increasingLists.map f) ys).mpr h'
      have hp : P (digits w) :=
        Eq.mp (congrArg P (action_digits f w)) (Eq.mpr (congrArg (fun v => P (digits v)) hw) y.property)
      exact ⟨⟨w,hp⟩,Subtype.ext hw⟩

/-- Immediate extension of legal digit histories. The parent is not
required to be a legal word in the relation; closedPrefix closure proves it. -/
def digitStep (P : List Nat → Prop) (q p : List Nat) : Prop :=
  P q ∧ ∃ a : Nat, q=p++[a]

def continuation {A : RelationalOrder.{u}} (P : List Nat → Prop) (p : List Nat)
    (w v : Word A) : Prop :=
  P (p++digits w) ∧ (OrderFunctor.increasingLists.obj A).extensionLex w v

/-- The continuation induction from Article 4, Section 7, for an arbitrary
closedPrefix-closed language with a well-founded immediate-extension relation. -/
theorem continuation_accessible {A : RelationalOrder.{u}} (hA : WellFounded A.lt)
    (P : List Nat → Prop) (closedPrefix : ∀ p w, P (p++w) → P p)
    (wf : WellFounded (digitStep P)) :
    ∀ p (w : Word A), P (p++digits w) → Acc (continuation P p) w := by
  intro p
  induction p using wf.induction with
  | h p ih =>
    have all : ∀ u : Alphabet A, ∀ w : Word A,
        P ((p++[u.val.length])++digits w) → Acc (continuation P p) (u::w) := by
      intro u
      induction u using (Capability.Operator.increasingListDilator.preserves.wf A hA).induction with
      | h u smaller =>
        intro w hw
        have hp : P (p++[u.val.length]) := closedPrefix _ _ hw
        have ds : digitStep P (p++[u.val.length]) p := ⟨hp,⟨_,rfl⟩⟩
        have acc := ih _ ds w hw
        induction acc with
        | intro w _ sub =>
          constructor
          intro v hv
          cases v with
          | nil => exact False.elim hv.2
          | cons a v =>
            have hv' : P ((p++[a.val.length])++digits v) := by
              simpa [digits,List.append_assoc] using hv.1
            rcases hv.2 with h|⟨rfl,h⟩
            · exact smaller a h v hv'
            · exact sub v ⟨hv',h⟩ hv'
    intro w hw
    cases w with
    | nil =>
      constructor
      intro v hv
      cases v with
      | nil => exact False.elim hv.2
      | cons u v =>
        exact all u v (by simpa [digits,List.append_assoc] using hv.1)
    | cons u w => exact all u w (by simpa [digits,List.append_assoc] using hw)

theorem language_wf {A : RelationalOrder.{u}} (hA : WellFounded A.lt)
    (P : List Nat → Prop) (closedPrefix : ∀ p w, P (p++w) → P p)
    (wf : WellFounded (digitStep P)) :
    WellFounded ((language P).obj A).lt := by
  have main := continuation_accessible hA P closedPrefix wf []
  have aux (w : Word A) (h : Acc (continuation P []) w) :
      ∀ hp : P (digits w), Acc ((language P).obj A).lt ⟨w,hp⟩ := by
    induction h with
    | intro w _ ih =>
      intro hp
      constructor
      intro v hv
      exact ih v.val ⟨v.property,hv⟩ v.property
  exact ⟨fun w => aux w.val (main w.val w.property) w.property⟩

def decoratedDilator (P : List Nat → Prop)
    (closedPrefix : ∀ p w, P (p++w) → P p) (wf : WellFounded (digitStep P)) :
    Capability.Operator.DilatorSpec (language.{u} P) :=
  ⟨finiteSupports P,⟨fun _ hA => language_wf hA P closedPrefix wf⟩⟩

end DecoratedHistory
end OrdinalAnalysis

#print axioms OrdinalAnalysis.DecoratedHistory.finiteSupports
#print axioms OrdinalAnalysis.DecoratedHistory.continuation_accessible
#print axioms OrdinalAnalysis.DecoratedHistory.decoratedDilator
