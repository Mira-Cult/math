import GuardedSequent.Stock.StockAxioms
namespace RichGentzen.Stock
open Z3Source
variable {k : Nat} {C D : Br} {c : Ctx} {ρ : Env k} {a b : Fm} {Γ Δ : List Fm}

def Plus (ρ : Env k) (Γ : List Fm) (C : Br) := ∀ a ∈ Γ, ev ρ a C
def Minus (ρ : Env k) (Γ : List Fm) (C : Br) := ∀ a ∈ Γ, (ev ρ a).dual C

def Valid (k : Nat) (c : Ctx) (q : Seq) :=
  ∀ (ρ : Env k) (C : Br), Stable c ρ ρ C → Plus ρ q.ant C → Minus ρ q.suc C → Raw k C

def Plus.mono (p : Plus ρ Γ C) (d : C ⊆ D) : Plus ρ Γ D :=
  fun a h => (ev ρ a).mono (p a h) d
def Minus.mono (p : Minus ρ Γ C) (d : C ⊆ D) : Minus ρ Γ D :=
  fun a h => (ev ρ a).dual.mono (p a h) d

def Plus.cons (p : Plus ρ Γ C) (g : ev ρ a C) : Plus ρ (a::Γ) C := by
  intro b m
  by_cases u : b = a
  · subst b; exact g
  · exact p b (List.mem_of_ne_of_mem u m)
def Minus.cons (p : Minus ρ Γ C) (g : (ev ρ a).dual C) : Minus ρ (a::Γ) C := by
  intro b m
  by_cases u : b = a
  · subst b; exact g
  · exact p b (List.mem_of_ne_of_mem u m)
def Plus.head (p : Plus ρ (a::Γ) C) : ev ρ a C := p a List.mem_cons_self
def Minus.head (p : Minus ρ (a::Γ) C) : (ev ρ a).dual C := p a List.mem_cons_self
def Plus.tail (p : Plus ρ (a::Γ) C) : Plus ρ Γ C := fun a h => p a (List.Mem.tail _ h)
def Minus.tail (p : Minus ρ (a::Γ) C) : Minus ρ Γ C := fun a h => p a (List.Mem.tail _ h)

def preimage {Γ : List Fm} (f : Fm → Fm) (x : Fm) (g : x ∈ Γ.map f) : {a // a ∈ Γ ∧ f a = x} := by
  cases Γ with
  | nil => simp at g
  | cons a w =>
    by_cases e : f a = x
    · exact ⟨a,by simp,e⟩
    · have t : x ∈ w.map f := by simpa [Ne.symm e] using g
      obtain ⟨b,u,j⟩ := preimage f x t
      exact ⟨b,List.mem_cons_of_mem _ u,j⟩
termination_by structural Γ

def Plus.lift (p : Plus ρ Γ C) (s : S) (v : V k s) :
    Plus (ins ρ s 0 v) (Γ.map (Fm.lift s 0)) C := by
  intro x h
  obtain ⟨a,m,l⟩ := preimage (Fm.lift s 0) x h
  subst x
  rw [ev_lift]; exact p a m
def Minus.lift (p : Minus ρ Γ C) (s : S) (v : V k s) :
    Minus (ins ρ s 0 v) (Γ.map (Fm.lift s 0)) C := by
  intro x h
  obtain ⟨a,m,l⟩ := preimage (Fm.lift s 0) x h
  subst x
  rw [ev_lift]; exact p a m

def Valid.right (p : Valid k c ⟨Γ,a::Δ⟩)
    (r : Stable c ρ ρ C) (u : Plus ρ Γ C) (v : Minus ρ Δ C) : ev ρ a C :=
  (ev ρ a).build (fun D d w => p ρ D (r.mono d) (u.mono d) ((v.mono d).cons w))

def Valid.left (p : Valid k c ⟨a::Γ,Δ⟩)
    (r : Stable c ρ ρ C) (u : Plus ρ Γ C) (v : Minus ρ Δ C) : (ev ρ a).dual C :=
  fun D d w => p ρ D (r.mono d) ((u.mono d).cons w) (v.mono d)

def Valid.cut (p : Valid k c ⟨Γ,a::Δ⟩) (q : Valid k c ⟨a::Γ,Δ⟩) :
    Valid k c ⟨Γ,Δ⟩ :=
  fun _ _ r u v => q _ _ r (u.cons (p.right r u v)) v

def Valid.impR (p : Valid k c ⟨a::Γ,b::Δ⟩) :
    Valid k c ⟨Γ,(.imp a b)::Δ⟩ := by
  intro ρ C r u v
  apply Fact.app _ v.head
  exact Fact.introArr (fun _ d q => p.right (r.mono d) ((u.mono d).cons q) (v.tail.mono d))

def Valid.impL (p : Valid k c ⟨Γ,a::Δ⟩) (q : Valid k c ⟨b::Γ,Δ⟩) :
    Valid k c ⟨(.imp a b)::Γ,Δ⟩ :=
  fun _ _ r u v => q _ _ r (u.tail.cons (Fact.applyArr u.head (p.right r u.tail v))) v

def Valid.andR (p : Valid k c ⟨Γ,a::Δ⟩) (q : Valid k c ⟨Γ,b::Δ⟩) :
    Valid k c ⟨Γ,(.and a b)::Δ⟩ :=
  fun ρ _ r u v => Fact.app (X := ev ρ (.and a b)) ⟨p.right r u v.tail,q.right r u v.tail⟩ v.head

def Valid.orL (p : Valid k c ⟨a::Γ,Δ⟩) (q : Valid k c ⟨b::Γ,Δ⟩) :
    Valid k c ⟨(.or a b)::Γ,Δ⟩ :=
  fun _ _ r u v => u.head _ (List.Subset.refl _) ⟨p.left r u.tail v,q.left r u.tail v⟩

def Valid.orR1 (p : Valid k c ⟨Γ,a::Δ⟩) :
    Valid k c ⟨Γ,(.or a b)::Δ⟩ := by
  intro ρ C r u v
  apply Fact.app _ v.head
  exact fun _ d w => Fact.app ((ev ρ a).mono (p.right r u v.tail) d) w.1

def Valid.orR2 (p : Valid k c ⟨Γ,b::Δ⟩) :
    Valid k c ⟨Γ,(.or a b)::Δ⟩ := by
  intro ρ C r u v
  apply Fact.app _ v.head
  exact fun _ d w => Fact.app ((ev ρ b).mono (p.right r u v.tail) d) w.2

variable {s : S} {t : Tm}

def Valid.allL (hk : 1 < k) (g : t.has c s = true)
    (p : Valid k c ⟨a.subst s 0 t::Γ,Δ⟩) : Valid k c ⟨.all s a::Γ,Δ⟩ := by
  intro ρ C r u v
  apply p _ _ r _ v
  apply u.tail.cons
  rw [ev_subst _ _ _ _ ((OpenWf.tm_has t c s).mp g).2]
  exact Fact.applyArr (u.head (tv ρ s t)) (Rel.left (r.obj hk g))

def Valid.exR (hk : 1 < k) (g : t.has c s = true)
    (p : Valid k c ⟨Γ,a.subst s 0 t::Δ⟩) : Valid k c ⟨Γ,.ex s a::Δ⟩ := by
  intro ρ C r u v
  have q := p.right r u v.tail
  rw [ev_subst _ _ _ _ ((OpenWf.tm_has t c s).mp g).2] at q
  apply Fact.app _ v.head
  exact Fact.introEx (P := fun w => (Good s w).conj (ev (ins ρ s 0 w) a)) (tv ρ s t)
    ⟨Rel.left (r.obj hk g),q⟩

def Valid.allR (hk : 1 < k)
    (p : Valid k (c.push s) ⟨Γ.map (Fm.lift s 0),a :: Δ.map (Fm.lift s 0)⟩) :
    Valid k c ⟨Γ,.all s a :: Δ⟩ := by
  intro ρ C r u v
  apply Fact.app _ v.head
  intro w
  exact Fact.introArr (fun _ d g => p.right ((r.mono d).more (Good.refl hk g))
    ((u.mono d).lift s w) ((v.tail.mono d).lift s w))

def Valid.exL (hk : 1 < k)
    (p : Valid k (c.push s) ⟨a :: Γ.map (Fm.lift s 0),Δ.map (Fm.lift s 0)⟩) :
    Valid k c ⟨.ex s a :: Γ,Δ⟩ := by
  intro ρ C r u v
  apply u.head _ (List.Subset.refl _)
  intro w R d q
  exact p _ _ ((r.mono d).more (Good.refl hk q.1))
    (((u.tail.mono d).lift s w).cons q.2) ((v.mono d).lift s w)

def Valid.replace (hk : 1 < k) {w : Tm} (g : t.has c s = true) (j : w.has c s = true)
    (z : a.wf (c.push s) = true) :
    Valid k c ⟨[.eq s t w,a.subst s 0 t],[a.subst s 0 w]⟩ := by
  intro ρ C r u v
  have e := u.tail.head
  apply Fact.app _ v.head
  rw [ev_subst _ _ _ _ ((OpenWf.tm_has t c s).mp g).2] at e
  rw [ev_subst _ _ _ _ ((OpenWf.tm_has w c s).mp j).2]
  exact (((r.more (s := s) (u := tv ρ s t) (v := tv ρ s w) u.head).resp hk z)
    C (List.Subset.refl _)).mp e

end RichGentzen.Stock
