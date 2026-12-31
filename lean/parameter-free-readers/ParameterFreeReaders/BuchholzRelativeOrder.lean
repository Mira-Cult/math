import ParameterFreeReaders.BuchholzRelativeSupport
set_option autoImplicit false
universe u v w
namespace ParameterFreeReaders.Buchholz.Relative
variable {X : Type u} {Y : Type v}

theorem before_irrefl {r : X→X→Prop} (hr : ∀ x, ¬ r x x) (w : Word X) : ¬Before r w w := by
  induction w with
  | zero => intro h; cases h
  | atom x t it =>
    intro h
    cases h with
    | atom h => exact hr _ h
    | atomTail h => exact it h
  | pos i a t ia it =>
    intro h
    cases h with
    | index h => omega
    | arg h => exact ia h
    | tail h => exact it h

theorem before_trans {r : X→X→Prop} (hr : ∀ x y z, r x y→r y z→r x z)
    {w u v : Word X} (h : Before r w u) (h' : Before r u v) : Before r w v := by
  induction h generalizing v with
  | zeroAtom => cases h' <;> constructor
  | zeroPos => cases h' <;> constructor
  | atom h =>
    cases h' with
    | atom h' => exact .atom (hr _ _ _ h h')
    | atomTail => exact .atom h
    | atomPos => exact .atomPos
  | atomTail h ih =>
    cases h' with
    | atom h' => exact .atom h'
    | atomTail h' => exact .atomTail (ih h')
    | atomPos => exact .atomPos
  | atomPos => cases h' <;> exact .atomPos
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

theorem before_total {r : X→X→Prop} (hr : ∀ x y, x=y ∨ r x y ∨ r y x)
    (w u : Word X) : w=u ∨ Before r w u ∨ Before r u w := by
  induction w generalizing u with
  | zero =>
    cases u with
    | zero => exact Or.inl rfl
    | atom => exact Or.inr (Or.inl .zeroAtom)
    | pos => exact Or.inr (Or.inl .zeroPos)
  | atom x t ih =>
    cases u with
    | zero => exact Or.inr (Or.inr .zeroAtom)
    | pos => exact Or.inr (Or.inl .atomPos)
    | atom y u =>
      rcases hr x y with rfl|h|h
      · rcases ih u with h|h|h
        · rw [h]; exact Or.inl rfl
        · exact Or.inr (Or.inl (.atomTail h))
        · exact Or.inr (Or.inr (.atomTail h))
      · exact Or.inr (Or.inl (.atom h))
      · exact Or.inr (Or.inr (.atom h))
  | pos i a t ia it =>
    cases u with
    | zero => exact Or.inr (Or.inr .zeroPos)
    | atom => exact Or.inr (Or.inr .atomPos)
    | pos j b u =>
      rcases Nat.lt_trichotomy i j with h|h|h
      · exact Or.inr (Or.inl (.index h))
      · subst j
        rcases ia b with rfl|h|h
        · rcases it u with h|h|h
          · rw [h]; exact Or.inl rfl
          · exact Or.inr (Or.inl (.tail h))
          · exact Or.inr (Or.inr (.tail h))
        · exact Or.inr (Or.inl (.arg h))
        · exact Or.inr (Or.inr (.arg h))
      · exact Or.inr (Or.inr (.index h))

theorem map_id (w : Word X) : map id w=w := by
  induction w <;> simp_all [map]

theorem map_comp {Z : Type w} (f : X→Y) (g : Y→Z) (w : Word X) :
    map (g∘f) w=map g (map f w) := by
  induction w <;> simp_all [map]

theorem map_range (f : X→Y) (w : Word Y) :
    (∃ a, map f a=w) ↔ ∀ y∈Support w, ∃ x, f x=y := by
  constructor
  · rintro ⟨a,rfl⟩
    rw [map_support]
    intro y hy
    obtain ⟨x,_,e⟩ := List.mem_map.mp hy
    exact ⟨x,e⟩
  · intro h
    let P : Y→Prop := fun y=>∃ x, f x=y
    let a := attach P w h
    let g : {y // P y}→X := fun y=>Classical.choose y.property
    have e : f∘g=Subtype.val := by
      funext y
      exact Classical.choose_spec y.property
    refine ⟨map g a,?_⟩
    rw [←map_comp,e,map_attach]

theorem map_legal_range {r : X→X→Prop} {s : Y→Y→Prop}
    (f : X→Y) (hf : Function.Injective f)
    (h : ∀ a b, s (f a) (f b)→r a b) {n : Nat}
    (w : Word Y) (hw : Legal n s w) (hs : ∀ y∈Support w, ∃ x, f x=y) :
    ∃ a, Legal n r a ∧ map f a=w := by
  obtain ⟨a,e⟩ := (map_range f w).mpr hs
  exact ⟨a,map_legal_reflect hf h a (e ▸ hw),e⟩

#print axioms before_irrefl
#print axioms before_trans
#print axioms before_total
#print axioms map_legal_range
end ParameterFreeReaders.Buchholz.Relative
