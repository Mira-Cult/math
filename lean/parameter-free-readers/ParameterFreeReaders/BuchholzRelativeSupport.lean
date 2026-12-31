import ParameterFreeReaders.BuchholzRelativeExpansion
set_option autoImplicit false
universe u v
namespace ParameterFreeReaders.Buchholz.Relative
open ParameterFreeReaders.Buchholz
variable {X : Type u} {Y : Type v}

theorem head_support (w : Word X) : ∀ x∈Support (head w), x∈Support w := by
  cases w <;> simp [head,Support]
  intro x h; exact Or.inl h

theorem gen_support (j : Nat) (w : Word X) :
    ∀ a∈gen j w, ∀ x∈Support a, x∈Support w := by
  induction w with
  | zero => simp [gen]
  | atom x t it =>
    intro a ha y hy
    exact List.mem_cons_of_mem _ (it a ha y hy)
  | pos i a t ia it =>
    intro b hb x hx
    simp only [gen,List.mem_append] at hb
    rcases hb with hb|hb
    · split at hb
      · simp at hb
      · rcases List.mem_cons.mp hb with rfl|hb
        · exact List.mem_append_left _ hx
        · exact List.mem_append_left _ (ia b hb x hx)
    · exact List.mem_append_right _ (it b hb x hx)

theorem map_congr_support (w : Word X) {f g : X→Y}
    (h : ∀ x∈Support w, f x=g x) : map f w=map g w := by
  induction w with
  | zero => rfl
  | atom x t it =>
    simp [map,h x (by simp [Support]),it (fun y hy=>h y (by simp [Support,hy]))]
  | pos i a t ia it =>
    simp [map,ia (fun x hx=>h x (by simp [Support,hx])),
      it (fun x hx=>h x (by simp [Support,hx]))]

theorem map_before_local {r : X→X→Prop} {s : Y→Y→Prop} (f : X→Y)
    {w u : Word X} (e : Before r w u)
    (h : ∀ a∈Support w, ∀ b∈Support u, r a b→s (f a) (f b)) :
    Before s (map f w) (map f u) := by
  induction e with
  | zeroAtom => exact .zeroAtom
  | zeroPos => exact .zeroPos
  | atom e => exact .atom (h _ (by simp [Support]) _ (by simp [Support]) e)
  | atomTail _ ih =>
    exact .atomTail (ih (fun a ha b hb=>h a (by simp [Support,ha]) b (by simp [Support,hb])))
  | atomPos => exact .atomPos
  | index e => exact .index e
  | arg _ ih =>
    exact .arg (ih (fun a ha b hb=>h a (by simp [Support,ha]) b (by simp [Support,hb])))
  | tail _ ih =>
    exact .tail (ih (fun a ha b hb=>h a (by simp [Support,ha]) b (by simp [Support,hb])))

theorem map_legal_local {r : X→X→Prop} {s : Y→Y→Prop} {f : X→Y}
    {n : Nat} (w : Word X) (hw : Legal n r w)
    (h : ∀ a∈Support w, ∀ b∈Support w, r a b→s (f a) (f b)) :
    Legal n s (map f w) := by
  have tb {a t : Word X} (e : tailBelow r a t)
      (h' : ∀ x∈Support t, ∀ y∈Support a, r x y→s (f x) (f y)) :
      tailBelow s (map f a) (map f t) := by
    rcases e with e|e|e
    · exact Or.inl (by rw [e];rfl)
    · rw [tailBelow,map_head,e]; exact Or.inr (Or.inl rfl)
    · rw [tailBelow,map_head]
      exact Or.inr (Or.inr (map_before_local f e (fun x hx y hy=>h' x (head_support _ x hx) y hy)))
  induction w with
  | zero => trivial
  | atom x t it =>
    refine ⟨it hw.1 (fun a ha b hb=>h a (by simp [Support,ha]) b (by simp [Support,hb])),?_⟩
    exact tb hw.2 (fun a ha b hb=>h a (by simp [Support,ha]) b (by simp [Support] at hb ⊢; exact Or.inl hb))
  | pos i a t ia it =>
    refine ⟨hw.1,ia hw.2.1 (fun x hx y hy=>h x (by simp [Support,hx]) y (by simp [Support,hy])),
      it hw.2.2.1 (fun x hx y hy=>h x (by simp [Support,hx]) y (by simp [Support,hy])),?_,?_⟩
    · intro q hq
      rw [map_gen] at hq
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hq
      exact map_before_local f (hw.2.2.2.1 b hb)
        (fun x hx y hy=>h x (by simp [Support,gen_support i a b hb x hx]) y (by simp [Support,hy]))
    · exact tb hw.2.2.2.2 (fun x hx y hy=>h x (by simp [Support,hx]) y (by simp [Support] at hy ⊢; exact Or.inl hy))

/-- Insert evidence for all and only the finitely occurring atoms. -/
def attach (P : X→Prop) : (w : Word X)→(∀ x∈Support w,P x)→Word {x // P x}
  | .zero,_ => .zero
  | .atom x t,h => .atom ⟨x,h x (by simp [Support])⟩
      (attach P t (fun y hy=>h y (by simp [Support,hy])))
  | .pos i a t,h => .pos i
      (attach P a (fun x hx=>h x (by simp [Support,hx])))
      (attach P t (fun x hx=>h x (by simp [Support,hx])))

theorem map_attach (P : X→Prop) (w : Word X) (h : ∀ x∈Support w,P x) :
    map Subtype.val (attach P w h)=w := by
  induction w with
  | zero => rfl
  | atom x t it => simp [attach,map,it]
  | pos i a t ia it => simp [attach,map,ia,it]

theorem erase_support_F (t : Term) : ∀ a∈Support (erase t), a∈F 0 t := by
  induction t with
  | zero => simp [erase,Support]
  | cons i a t ia it =>
    intro b hb
    by_cases h : i=0
    · subst i
      simp only [erase,ite_true,Support,List.mem_cons] at hb
      rcases hb with rfl|hb
      · simp [F]
      · simp [F,it b hb]
    · have hi : 0<i := by omega
      simp only [erase,h,ite_false,Support,List.mem_append] at hb
      rcases hb with hb|hb
      · simp [F,h,hi,ia b hb]
      · simp [F,h,hi,it b hb]

theorem erase_support_bounded (n : Nat) (t : Term) (ht : Bounded n t) :
    ∀ a∈Support (erase t), Bounded n a := by
  induction t with
  | zero => simp [erase,Support]
  | cons i a t ia it =>
    intro b hb
    by_cases h : i=0
    · subst i
      simp only [erase,ite_true,Support,List.mem_cons] at hb
      rcases hb with rfl|hb
      · exact ht.2.1
      · exact it ht.2.2 _ hb
    · simp only [erase,h,ite_false,Support,List.mem_append] at hb
      rcases hb with hb|hb
      · exact ia ht.2.1 _ hb
      · exact it ht.2.2 _ hb

#print axioms map_legal_local
#print axioms map_attach
#print axioms erase_support_F
end ParameterFreeReaders.Buchholz.Relative
