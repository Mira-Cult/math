import ParameterFreeReaders.BuchholzPadding

/-! Buchholz's positive-index grammar with opaque low atoms. The
ordinary finite-index notation is reused by interpreting each low atom
as an index-zero principal. -/
set_option autoImplicit false
universe u v
namespace ParameterFreeReaders.Buchholz.Relative

inductive Word (X : Type u) where
  | zero : Word X
  | atom : X → Word X → Word X
  | pos : Nat → Word X → Word X → Word X

variable {X : Type u} {Y : Type v}
inductive Before (r : X→X→Prop) : Word X→Word X→Prop where
  | zeroAtom {x t} : Before r .zero (.atom x t)
  | zeroPos {i a t} : Before r .zero (.pos i a t)
  | atom {x y t u} : r x y → Before r (.atom x t) (.atom y u)
  | atomTail {x t u} : Before r t u → Before r (.atom x t) (.atom x u)
  | atomPos {x t i a u} : Before r (.atom x t) (.pos i a u)
  | index {i j a b t u} : i<j → Before r (.pos i a t) (.pos j b u)
  | arg {i a b t u} : Before r a b → Before r (.pos i a t) (.pos i b u)
  | tail {i a t u} : Before r t u → Before r (.pos i a t) (.pos i a u)

def head : Word X→Word X
  | .zero => .zero
  | .atom x _ => .atom x .zero
  | .pos i a _ => .pos i a .zero

def tailBelow (r : X→X→Prop) (h t : Word X) : Prop :=
  t=.zero ∨ head t=h ∨ Before r (head t) h

def gen (j : Nat) : Word X→List (Word X)
  | .zero => []
  | .atom _ t => gen j t
  | .pos i a t => (if i<j then [] else a::gen j a) ++ gen j t

def Support : Word X→List X
  | .zero => []
  | .atom x t => x::Support t
  | .pos _ a t => Support a ++ Support t

def Legal (n : Nat) (r : X→X→Prop) : Word X→Prop
  | .zero => True
  | .atom x t => Legal n r t ∧ tailBelow r (.atom x .zero) t
  | .pos i a t => (0<i ∧ i≤n) ∧ Legal n r a ∧ Legal n r t ∧
      (∀ q∈gen i a, Before r q a) ∧ tailBelow r (.pos i a .zero) t

def map (f : X→Y) : Word X→Word Y
  | .zero => .zero
  | .atom x t => .atom (f x) (map f t)
  | .pos i a t => .pos i (map f a) (map f t)

theorem map_support (f : X→Y) (w : Word X) :
    Support (map f w)=(Support w).map f := by
  induction w <;> simp_all [Support,map]

theorem map_gen (f : X→Y) (j : Nat) (w : Word X) :
    gen j (map f w)=(gen j w).map (map f) := by
  induction w <;> simp_all [gen,map]
  split <;> simp_all

theorem map_head (f : X→Y) (w : Word X) : head (map f w)=map f (head w) := by
  cases w <;> rfl

theorem map_injective {f : X→Y} (hf : Function.Injective f) :
    Function.Injective (map f) := by
  intro w
  induction w with
  | zero =>
    intro u h; cases u <;> simp_all [map]
  | atom x t ih =>
    intro u h
    cases u with
    | zero => cases h
    | atom y u =>
      injection h with e ec
      rw [hf e,ih ec]
    | pos => cases h
  | pos i a t ia it =>
    intro u h
    cases u with
    | zero => cases h
    | atom => cases h
    | pos j b u =>
      injection h with e ea et
      rw [e,ia ea,it et]

theorem map_before {r : X→X→Prop} {s : Y→Y→Prop} (f : X→Y)
    (h : ∀ a b, r a b→s (f a) (f b)) {w u : Word X} :
    Before r w u → Before s (map f w) (map f u) := by
  intro e
  induction e with
  | zeroAtom => exact .zeroAtom
  | zeroPos => exact .zeroPos
  | atom e => exact .atom (h _ _ e)
  | atomTail _ ih => exact .atomTail ih
  | atomPos => exact .atomPos
  | index e => exact .index e
  | arg _ ih => exact .arg ih
  | tail _ ih => exact .tail ih

private theorem atom_cases {s : Y→Y→Prop} {x y : Y} {t u : Word Y}
    (e : Before s (.atom x t) (.atom y u)) :
    s x y ∨ (x=y ∧ Before s t u) := by
  cases e with
  | atom e => exact Or.inl e
  | atomTail e => exact Or.inr ⟨rfl,e⟩

private theorem pos_cases {s : Y→Y→Prop} {i j : Nat} {a b t u : Word Y}
    (e : Before s (.pos i a t) (.pos j b u)) :
    i<j ∨ (i=j ∧ Before s a b) ∨ (i=j ∧ a=b ∧ Before s t u) := by
  cases e with
  | index e => exact Or.inl e
  | arg e => exact Or.inr (Or.inl ⟨rfl,e⟩)
  | tail e => exact Or.inr (Or.inr ⟨rfl,rfl,e⟩)

theorem map_before_reflect {r : X→X→Prop} {s : Y→Y→Prop} (f : X→Y)
    (hf : Function.Injective f) (h : ∀ a b, s (f a) (f b)→r a b) :
    ∀ w u, Before s (map f w) (map f u) → Before r w u := by
  intro w
  induction w with
  | zero =>
    intro u e
    cases u with
    | zero => cases e
    | atom => exact .zeroAtom
    | pos => exact .zeroPos
  | atom x t ih =>
    intro u e
    cases u with
    | zero => cases e
    | pos => exact .atomPos
    | atom y u =>
      rcases atom_cases e with e|⟨he,et⟩
      · exact .atom (h _ _ e)
      · have eq := hf he
        subst y
        exact .atomTail (ih _ et)
  | pos i a t ia it =>
    intro u e
    cases u with
    | zero => cases e
    | atom => cases e
    | pos j b u =>
      rcases pos_cases e with hi|⟨hij,ha⟩|⟨hij,he,ht⟩
      · exact .index hi
      · subst j; exact .arg (ia _ ha)
      · subst j
        have eq := map_injective hf he
        subst b
        exact .tail (it _ ht)

theorem map_legal {r : X→X→Prop} {s : Y→Y→Prop} {f : X→Y}
    (h : ∀ a b, r a b→s (f a) (f b)) {n : Nat} (w : Word X) :
    Legal n r w→Legal n s (map f w) := by
  have hb (a t : Word X) (e : tailBelow r a t) : tailBelow s (map f a) (map f t) := by
    rcases e with e|e|e
    · exact Or.inl (by rw [e];rfl)
    · rw [tailBelow,map_head,e]; exact Or.inr (Or.inl rfl)
    · rw [tailBelow,map_head]; exact Or.inr (Or.inr (map_before f h e))
  induction w with
  | zero => exact id
  | atom x t it => intro ht; exact ⟨it ht.1,hb _ _ ht.2⟩
  | pos i a t ia it =>
    intro ht
    refine ⟨ht.1,ia ht.2.1,it ht.2.2.1,?_,hb _ _ ht.2.2.2.2⟩
    intro q hq
    rw [map_gen] at hq
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hq
    exact map_before f h (ht.2.2.2.1 w hw)

theorem map_legal_reflect {r : X→X→Prop} {s : Y→Y→Prop} {f : X→Y}
    (hf : Function.Injective f) (h : ∀ a b, s (f a) (f b)→r a b) {n : Nat} (w : Word X) :
    Legal n s (map f w)→Legal n r w := by
  have hb (a t : Word X) (e : tailBelow s (map f a) (map f t)) : tailBelow r a t := by
    rw [tailBelow,map_head] at e
    rcases e with e|e|e
    · exact Or.inl (map_injective hf (show map f t=map f .zero from e))
    · exact Or.inr (Or.inl (map_injective hf e))
    · exact Or.inr (Or.inr (map_before_reflect f hf h _ _ e))
  induction w with
  | zero => exact id
  | atom x t it =>
    intro ht; exact ⟨it ht.1,hb _ _ ht.2⟩
  | pos i a t ia it =>
    intro ht
    refine ⟨ht.1,ia ht.2.1,it ht.2.2.1,?_,hb _ _ ht.2.2.2.2⟩
    intro q hq
    have hq' : map f q∈gen i (map f a) := by rw [map_gen]; exact List.mem_map_of_mem hq
    exact map_before_reflect f hf h _ _ (ht.2.2.2.1 _ hq')

#print axioms map_support
#print axioms map_before_reflect
#print axioms map_legal
#print axioms map_legal_reflect
end ParameterFreeReaders.Buchholz.Relative
