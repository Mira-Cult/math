import GuardedSequent.Semantics.Axioms
/-! Sequent validity over the cut-free pole. The mix operation uses
double orthogonality, not a cut or extra theory rule in the output. -/
namespace RichGentzen
open Z3Source
variable {k : Nat} {C D : Br} {c : Ctx} {ρ : Env k} {a b : Fm} {Γ Δ : List Fm}

def Plus (ρ : Env k) (Γ : List Fm) (C : Br) := ∀ a ∈ Γ, ev ρ a C
def Minus (ρ : Env k) (Γ : List Fm) (C : Br) := ∀ a ∈ Γ, (ev ρ a).dual C

def Valid (k : Nat) (c : Ctx) (q : Seq) :=
  ∀ (ρ : Env k) (C : Br), Stable c ρ ρ C → Plus ρ q.ant C → Minus ρ q.suc C → Cof k C

theorem Plus.mono (p : Plus ρ Γ C) (d : C ⊆ D) : Plus ρ Γ D :=
  fun a h => (ev ρ a).mono (p a h) d
theorem Minus.mono (p : Minus ρ Γ C) (d : C ⊆ D) : Minus ρ Γ D :=
  fun a h => (ev ρ a).dual.mono (p a h) d

theorem Plus.cons (p : Plus ρ Γ C) (g : ev ρ a C) : Plus ρ (a::Γ) C := by
  intro b m
  rcases List.mem_cons.mp m with rfl|h
  · exact g
  · exact p b h
theorem Minus.cons (p : Minus ρ Γ C) (g : (ev ρ a).dual C) : Minus ρ (a::Γ) C := by
  intro b m
  rcases List.mem_cons.mp m with rfl|h
  · exact g
  · exact p b h
theorem Plus.head (p : Plus ρ (a::Γ) C) : ev ρ a C := p a List.mem_cons_self
theorem Minus.head (p : Minus ρ (a::Γ) C) : (ev ρ a).dual C := p a List.mem_cons_self
theorem Plus.tail (p : Plus ρ (a::Γ) C) : Plus ρ Γ C := fun a h => p a (List.Mem.tail _ h)
theorem Minus.tail (p : Minus ρ (a::Γ) C) : Minus ρ Γ C := fun a h => p a (List.Mem.tail _ h)

theorem Plus.lift (p : Plus ρ Γ C) (s : S) (v : V k s) :
    Plus (ins ρ s 0 v) (Γ.map (Fm.lift s 0)) C := by
  intro x h
  obtain ⟨a,m,rfl⟩ := List.mem_map.mp h
  rw [ev_lift]; exact p a m
theorem Minus.lift (p : Minus ρ Γ C) (s : S) (v : V k s) :
    Minus (ins ρ s 0 v) (Γ.map (Fm.lift s 0)) C := by
  intro x h
  obtain ⟨a,m,rfl⟩ := List.mem_map.mp h
  rw [ev_lift]; exact p a m

theorem insertSubs {i : Nat} (p : insertAt? i a Γ = some Δ) : a :: Γ ⊆ Δ := by
  induction Γ generalizing i Δ with
  | nil =>
    cases i <;> simp [insertAt?] at p
    subst Δ; exact List.Subset.refl _
  | cons b l ih =>
    cases i with
    | zero =>
      simp [insertAt?] at p; subst Δ; exact List.Subset.refl _
    | succ i =>
      simp only [insertAt?] at p
      obtain ⟨xs,f,rfl⟩ := Option.map_eq_some_iff.mp p
      have g := ih f
      intro v h
      simp only [List.mem_cons] at h
      rcases h with rfl|rfl|h
      · exact List.Mem.tail _ (g List.mem_cons_self)
      · exact List.mem_cons_self
      · exact List.Mem.tail _ (g (List.Mem.tail _ h))

theorem Valid.right (p : Valid k c ⟨Γ,a::Δ⟩)
    (r : Stable c ρ ρ C) (u : Plus ρ Γ C) (v : Minus ρ Δ C) : ev ρ a C :=
  (ev ρ a).build (fun D d w => p ρ D (r.mono d) (u.mono d) ((v.mono d).cons w))

theorem Valid.left (p : Valid k c ⟨a::Γ,Δ⟩)
    (r : Stable c ρ ρ C) (u : Plus ρ Γ C) (v : Minus ρ Δ C) : (ev ρ a).dual C :=
  fun D d w => p ρ D (r.mono d) ((u.mono d).cons w) (v.mono d)

theorem Valid.cut (p : Valid k c ⟨Γ,a::Δ⟩) (q : Valid k c ⟨a::Γ,Δ⟩) :
    Valid k c ⟨Γ,Δ⟩ :=
  fun _ _ r u v => q _ _ r (u.cons (p.right r u v)) v

theorem Valid.impR (p : Valid k c ⟨a::Γ,b::Δ⟩) :
    Valid k c ⟨Γ,(.imp a b)::Δ⟩ := by
  intro ρ C r u v
  apply Fact.app _ v.head
  exact Fact.introArr (fun _ d q => p.right (r.mono d) ((u.mono d).cons q) (v.tail.mono d))

theorem Valid.impL (p : Valid k c ⟨Γ,a::Δ⟩) (q : Valid k c ⟨b::Γ,Δ⟩) :
    Valid k c ⟨(.imp a b)::Γ,Δ⟩ :=
  fun _ _ r u v => q _ _ r (u.tail.cons (Fact.applyArr u.head (p.right r u.tail v))) v

theorem Valid.andR (p : Valid k c ⟨Γ,a::Δ⟩) (q : Valid k c ⟨Γ,b::Δ⟩) :
    Valid k c ⟨Γ,(.and a b)::Δ⟩ :=
  fun ρ _ r u v => Fact.app (X := ev ρ (.and a b)) ⟨p.right r u v.tail,q.right r u v.tail⟩ v.head

theorem Valid.orL (p : Valid k c ⟨a::Γ,Δ⟩) (q : Valid k c ⟨b::Γ,Δ⟩) :
    Valid k c ⟨(.or a b)::Γ,Δ⟩ :=
  fun _ _ r u v => u.head _ (List.Subset.refl _) ⟨p.left r u.tail v,q.left r u.tail v⟩

theorem Valid.orR1 (p : Valid k c ⟨Γ,a::Δ⟩) :
    Valid k c ⟨Γ,(.or a b)::Δ⟩ := by
  intro ρ C r u v
  apply Fact.app _ v.head
  exact fun _ d w => Fact.app ((ev ρ a).mono (p.right r u v.tail) d) w.1

theorem Valid.orR2 (p : Valid k c ⟨Γ,b::Δ⟩) :
    Valid k c ⟨Γ,(.or a b)::Δ⟩ := by
  intro ρ C r u v
  apply Fact.app _ v.head
  exact fun _ d w => Fact.app ((ev ρ b).mono (p.right r u v.tail) d) w.2

variable {s : S} {t : Tm}

theorem Valid.allL (hk : 1 < k) (g : t.has c s = true)
    (p : Valid k c ⟨a.subst s 0 t::Γ,Δ⟩) : Valid k c ⟨.all s a::Γ,Δ⟩ := by
  intro ρ C r u v
  apply p _ _ r _ v
  apply u.tail.cons
  rw [ev_subst _ _ _ _ ((OpenWf.tm_has t c s).mp g).2]
  exact Fact.applyArr (u.head (tv ρ s t)) (Rel.left (r.obj hk g))

theorem Valid.exR (hk : 1 < k) (g : t.has c s = true)
    (p : Valid k c ⟨Γ,a.subst s 0 t::Δ⟩) : Valid k c ⟨Γ,.ex s a::Δ⟩ := by
  intro ρ C r u v
  have q := p.right r u v.tail
  rw [ev_subst _ _ _ _ ((OpenWf.tm_has t c s).mp g).2] at q
  apply Fact.app _ v.head
  exact Fact.introEx (P := fun w => (Good s w).conj (ev (ins ρ s 0 w) a)) (tv ρ s t)
    ⟨Rel.left (r.obj hk g),q⟩

theorem Valid.allR (hk : 1 < k)
    (p : Valid k (c.push s) ⟨Γ.map (Fm.lift s 0),a :: Δ.map (Fm.lift s 0)⟩) :
    Valid k c ⟨Γ,.all s a :: Δ⟩ := by
  intro ρ C r u v
  apply Fact.app _ v.head
  intro w
  exact Fact.introArr (fun _ d g => p.right ((r.mono d).more (Good.refl hk g))
    ((u.mono d).lift s w) ((v.tail.mono d).lift s w))

theorem Valid.exL (hk : 1 < k)
    (p : Valid k (c.push s) ⟨a :: Γ.map (Fm.lift s 0),Δ.map (Fm.lift s 0)⟩) :
    Valid k c ⟨.ex s a :: Γ,Δ⟩ := by
  intro ρ C r u v
  apply u.head _ (List.Subset.refl _)
  intro w R d q
  exact p _ _ ((r.mono d).more (Good.refl hk q.1))
    (((u.tail.mono d).lift s w).cons q.2) ((v.mono d).lift s w)

theorem Valid.replace (hk : 1 < k) {w : Tm} (g : t.has c s = true) (j : w.has c s = true)
    (z : a.wf (c.push s) = true) :
    Valid k c ⟨[.eq s t w,a.subst s 0 t],[a.subst s 0 w]⟩ := by
  intro ρ C r u v
  have e := u.tail.head
  apply Fact.app _ v.head
  rw [ev_subst _ _ _ _ ((OpenWf.tm_has t c s).mp g).2] at e
  rw [ev_subst _ _ _ _ ((OpenWf.tm_has w c s).mp j).2]
  exact (((r.more (s := s) (u := tv ρ s t) (v := tv ρ s w) u.head).resp hk z)
    C (List.Subset.refl _)).mp e

end RichGentzen
