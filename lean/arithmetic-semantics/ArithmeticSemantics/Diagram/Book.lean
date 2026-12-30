import ArithmeticSemantics.Diagram.Structural

import ArithmeticSemantics.Diagram.Codes

/-! A maximal signed theory in each *fixed* stock context.
Consistency only quantifies over actual finite stock proofs. -/
namespace Z3Source.Diagram

variable {c : Ctx} {a : Fm} {xs ys : Signed}

def All (P : Fm → Prop) (xs : Signed) := ∀ a ∈ xs, P a

def Safe (c : Ctx) (P N : Fm → Prop) :=
  ∀ {xs ys}, All P xs → All N ys → ¬Der c xs ys

structure Book (c : Ctx) where
  yes : Fm → Prop
  no : Fm → Prop
  yw : ∀ a, yes a → a.wf c = true
  nw : ∀ a, no a → a.wf c = true
  ok : Safe c yes no

structure World (c : Ctx) extends Book c where
  total : ∀ a, a.wf c = true → yes a ∨ no a

variable {P N : Fm → Prop}

theorem All.nil : All P [] := by simp [All]

theorem All.cons (ha : P a) (h : All P xs) : All P (a::xs) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl|ht
  · exact ha
  · exact h x ht

theorem All.append (h : All P xs) (g : All P ys) : All P (xs ++ ys) := by
  intro u hu
  exact (List.mem_append.mp hu).elim (h u) (g u)

theorem All.mono (h : All P xs) (g : ∀ x, P x → N x) : All N xs :=
  fun x m => g x (h x m)

theorem All.wf (h : All P xs) (g : ∀ x, P x → x.wf c = true) : Fits c xs :=
  fun x m => g x (h x m)

theorem Book.apart (t : Book c) (g : t.yes a) (h : t.no a) : False :=
  t.ok (All.cons g All.nil) (All.cons h All.nil)
    ⟨.id a,by simp [infer,SeqOf,t.yw _ g]⟩

def add (a : Fm) (P : Fm → Prop) (b : Fm) := b = a ∨ P b

theorem extra (h : All (add a P) xs) :
    All P (xs.filter (· != a)) ∧ xs ⊆ a::xs.filter (· != a) := by
  constructor
  · intro b hb
    obtain ⟨hb,e⟩ := List.mem_filter.mp hb
    exact (h b hb).resolve_left (by simpa using e)
  · intro b hb
    by_cases e : b = a <;> simp [e,hb]

theorem branch (t : Book c) (e : a.wf c = true) :
    Safe c (add a t.yes) t.no ∨ Safe c t.yes (add a t.no) := by
  classical
  apply Classical.byContradiction
  intro bad
  have h := not_or.mp bad
  unfold Safe at h
  simp only [Classical.not_forall,Classical.not_not] at h
  obtain ⟨⟨x,y,hx,hy,p⟩,⟨u,v,hu,hv,q⟩⟩ := h
  obtain ⟨h1,m⟩ := extra hx
  obtain ⟨h2,n⟩ := extra hv
  have hl := h1.append hu
  have hr := hy.append h2
  have l := hl.wf t.yw
  have r := hr.wf t.nw
  apply t.ok hl hr
  refine cut e (adjust q l (Fits.cons e r) ?_ ?_) (adjust p (Fits.cons e l) r ?_ ?_)
  · exact fun _ z => List.mem_append_right _ z
  · intro b z
    rcases List.mem_cons.mp (n z) with rfl|s
    · simp
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ s)
  · intro b z
    rcases List.mem_cons.mp (m z) with rfl|s
    · simp
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ s)
  · exact fun _ z => List.mem_append_left _ z

def Includes (p q : Book c) := (∀ x, p.yes x → q.yes x) ∧ (∀ x, p.no x → q.no x)

theorem Includes.refl (p : Book c) : Includes p p := ⟨fun _ h => h,fun _ h => h⟩

theorem Includes.trans {p q r : Book c} (h : Includes p q) (g : Includes q r) :
    Includes p r := ⟨fun x a => g.1 x (h.1 x a),fun x a => g.2 x (h.2 x a)⟩

theorem issue (p : Book c) (n : Nat) :
    ∃ q : Book c, Includes p q ∧ ∀ x, key x = n → x.wf c = true → q.yes x ∨ q.no x := by
  by_cases f : ∃ x, key x = n ∧ x.wf c = true
  · obtain ⟨a,rfl,e⟩ := f
    rcases branch p e with h|h
    · let q : Book c := ⟨add a p.yes,p.no,by
        intro x g; rcases g with rfl|m; exact e; exact p.yw _ m,p.nw,h⟩
      exact ⟨q,⟨fun _ z => .inr z,fun _ z => z⟩,fun _ g _ => .inl (.inl (key_inj _ _ g))⟩
    · let q : Book c := ⟨p.yes,add a p.no,p.yw,by
        intro x g; rcases g with rfl|m; exact e; exact p.nw _ m,h⟩
      exact ⟨q,⟨fun _ z => z,fun _ z => .inr z⟩,fun _ g _ => .inr (.inl (key_inj _ _ g))⟩
  · exact ⟨p,.refl p,fun x g h => False.elim (f ⟨x,g,h⟩)⟩

noncomputable def walk (p : Book c) : Nat → Book c
  | 0 => p
  | n+1 => Classical.choose (issue (walk p n) n)

theorem grows (p : Book c) {i j : Nat} (e : i ≤ j) : Includes (walk p i) (walk p j) := by
  induction e with
  | refl => exact .refl _
  | @step n _ h =>
    rw [walk]
    exact h.trans (Classical.choose_spec (issue (walk p n) n)).1

theorem common {F : Nat → Fm → Prop} (mono : ∀ {i j}, i ≤ j → ∀ a, F i a → F j a)
    (h : All (fun a => ∃ n, F n a) xs) : ∃ n, All (F n) xs := by
  induction xs with
  | nil => exact ⟨0,.nil⟩
  | cons a xs ih =>
    obtain ⟨i,u⟩ := h a (by simp)
    obtain ⟨j,v⟩ := ih (fun x m => h x (List.mem_cons_of_mem _ m))
    exact ⟨max i j,.cons (mono (Nat.le_max_left _ _) _ u) (v.mono (mono (Nat.le_max_right _ _)))⟩

theorem extend (p : Book c) : ∃ t : World c, Includes p t.toBook := by
  let Y := fun a => ∃ i, (walk p i).yes a
  let N := fun a => ∃ i, (walk p i).no a
  have ok : Safe c Y N := by
    intro x y h g
    obtain ⟨i,u⟩ := common (F := fun i => (walk p i).yes) (fun e => (grows p e).1) h
    obtain ⟨j,v⟩ := common (F := fun i => (walk p i).no) (fun e => (grows p e).2) g
    exact (walk p (max i j)).ok (u.mono (grows p (Nat.le_max_left _ _)).1)
      (v.mono (grows p (Nat.le_max_right _ _)).2)
  have yw : ∀ x, Y x → x.wf c = true := by
    rintro x ⟨i,h⟩; exact (walk p i).yw _ h
  have nw : ∀ x, N x → x.wf c = true := by
    rintro x ⟨i,h⟩; exact (walk p i).nw _ h
  have all : ∀ x, x.wf c = true → Y x ∨ N x := by
    intro x h
    have u := (Classical.choose_spec (issue (walk p (key x)) (key x))).2 x rfl h
    exact u.imp (fun m => ⟨key x + 1,by rw [walk]; exact m⟩)
      (fun m => ⟨key x + 1,by rw [walk]; exact m⟩)
  exact ⟨⟨⟨Y,N,yw,nw,ok⟩,all⟩,⟨fun _ h => ⟨0,h⟩,fun _ h => ⟨0,h⟩⟩⟩

theorem counter (h : ¬Der c xs ys) (xw : Fits c xs) (yw : Fits c ys) :
    ∃ t : World c, All t.yes xs ∧ All t.no ys := by
  have ok : Safe c (· ∈ xs) (· ∈ ys) :=
    fun p q d => h (adjust d xw yw (fun _ m => p _ m) (fun _ m => q _ m))
  obtain ⟨t,g⟩ := extend ⟨_,_,xw,yw,ok⟩
  exact ⟨t,g.1,g.2⟩

end Z3Source.Diagram

