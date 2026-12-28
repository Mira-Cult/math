import GuardedSequent.CutProof.InternalProof
/-! Cut admissibility for the independent target calculus. This theorem
has no stock, guard, target-image or Henkin hypothesis. -/
namespace RichGentzen.Internal
open Signed
variable {k i n : Nat} {C R : Br} {a b t : E} {ρ η : Env k}

theorem reopen (r : Ready ρ) (n : Nat) (u : Allowed k i) :
    ∃ η : Env k, Ready η ∧ (∀ t j, j < n → ρ t j = η t j) ∧ η i n = u.val := by
  let q : Env k := fun t j => if h : t = i then if j = n then h.symm ▸ u.val else ρ t j else ρ t j
  refine ⟨q,?_,?_,?_⟩
  · intro t j e
    by_cases d : t = i
    · subst t
      by_cases l : j = n
      · subst j; simpa only [q,↓reduceDIte,↓reduceIte] using u.property
      · simpa only [q,↓reduceDIte,↓reduceIte,l] using r i j e
    · simpa only [q,d,↓reduceDIte] using r t j e
  · intro t j d
    by_cases e : t = i <;> simp [q,e,show j ≠ n by omega]
  · simp [q]

theorem Holds.transport (h : Holds ρ C R) (d : bound C ≤ n)
    (e : ∀ s j, j < n → ρ s j = η s j) : Holds η C R := by
  induction C with
  | nil => simp [Holds]
  | cons m C ih =>
    have b : bound C ≤ n := by cases m <;> simp only [bound] at d <;> omega
    apply Holds.cons (ih (fun _ a => h _ (List.mem_cons_of_mem _ a)) b)
    have u := h _ List.mem_cons_self
    cases m with
    | pos a | neg a =>
      simp only [bound] at d
      have l := localNames a (padded k) (fun s j g => e s j (by omega))
      simpa only [atSign,truth,l] using u

theorem room (m : neg (.all i a) ∈ C) (d : bound C ≤ n) : a.roof ≤ n := by
  induction C with
  | nil => simp at m
  | cons t C ih =>
    rcases List.mem_cons.mp m with rfl|w
    · simp only [bound,E.roof] at d; omega
    · apply ih w; cases t <;> simp only [bound] at d <;> omega

theorem validFresh (m : neg (.all i a) ∈ C) (d : bound C ≤ n)
    (b : i < k) (e : OK k [i] a .fm)
    (p : Valid k (neg (E.plug (.p i n) 0 a)::C)) : Valid k C := by
  intro ρ R r h
  apply Fact.app (X:=truth ρ (.all i a)) _ (h _ m)
  intro u
  obtain ⟨η,l,g,f⟩ := reopen r n u
  have v := p.conclude l (h.transport d g)
  unfold truth at v
  rw [instanceAt l _ e (.p b),eval,data,f] at v
  have j := localNames a (push ⟨i,u.val⟩ (padded k)) (fun s j t =>
    g s j (Nat.lt_of_lt_of_le t (room m d)))
  rw [←j] at v
  exact v

theorem validAllT (m : pos (.all i a) ∈ C) (e : OK k [i] a .fm)
    (u : OK k [] t (.obj i)) (p : Valid k (pos (E.plug t 0 a)::C)) : Valid k C := by
  intro ρ R r h
  obtain ⟨v,b,s,_⟩ := value r (padded k) u
  apply p _ _ r (h.cons ?_)
  change (eval ρ (padded k) (E.plug t 0 a)).2 R
  rw [instanceAt r _ e u,b]
  exact (h _ m) ⟨v,s⟩

theorem validProof (d : Proof k C) (w : Sorted k C) : Valid k C := by
  induction d with
  | bot m => exact fun _ _ _ h => h _ m
  | clash u v => exact fun _ _ _ h => Fact.app (h _ u) (h _ v)
  | @clashE C x y d m =>
    intro ρ R r h
    exact Fact.app (X:=truth ρ (.eq x y)) (equation d r h) (h _ m)
  | impossible d => exact fun _ _ r h => HasEq.absurd (equation d r h)
  | @notT _ a m _ ih =>
    have u : OK _ _ (.neg a) _ := w _ m
    cases u with
    | neg e => exact fun _ _ r h => ih (w.moreNeg e) _ _ r (h.cons (h (pos (.neg a)) m))
  | @notF _ a m _ ih =>
    have u : OK _ _ (.neg a) _ := w _ m
    cases u with
    | neg e =>
      intro ρ R r h
      exact ih (w.morePos e) _ _ r (h.cons ((truth ρ a).build (h _ m)))
  | @andT _ a b m _ ih =>
    have u : OK _ _ (.conj a b) _ := w _ m
    cases u with
    | conj e f =>
      intro ρ R r h
      have v : _ ∧ _ := h _ m
      exact ih ((w.morePos f).morePos e) _ _ r ((h.cons (m:=pos b) v.2).cons v.1)
  | @andF _ a b m _ _ ih jh =>
    have u : OK _ _ (.conj a b) _ := w _ m
    cases u with
    | conj e f =>
      intro ρ R r h
      exact Fact.app (X:=truth ρ (.conj a b))
        ⟨(ih (w.moreNeg e)).conclude r h,(jh (w.moreNeg f)).conclude r h⟩ (h _ m)
  | @allT _ i a t m v _ ih =>
    have u : OK k [] (.all i a) .fm := w _ m
    cases u with
    | all _ e => exact validAllT m e v (ih (w.morePos (opened e v)))
  | @fresh _ i a n m v _ ih =>
    have u : OK k [] (.all i a) .fm := w _ m
    cases u with
    | all b e => exact validFresh m v b e (ih (w.moreNeg (opened e (.p b))))
  | @betaT _ i a t m _ ih =>
    have u : OK k [] (.ap (.abs i a) t) .fm := w _ m
    intro ρ R r h
    have b := beta r (padded k) u
    apply ih (w.morePos b.1) _ _ r (h.cons ?_)
    rw [atSign,truth,←b.2]; exact h _ m
  | @betaF _ i a t m _ ih =>
    have u : OK k [] (.ap (.abs i a) t) .fm := w _ m
    intro ρ R r h
    have b := beta r (padded k) u
    apply ih (w.moreNeg b.1) _ _ r (h.cons ?_)
    rw [atSign,truth,←b.2]; exact h _ m
  | thin e _ ih =>
    exact fun _ _ r h => ih (fun _ v => w _ (e v)) _ _ r (fun _ v => h _ (e v))
  | cut e _ _ ih jh => exact (ih (w.moreNeg e)).cut (jh (w.morePos e))

theorem eliminate (d : Proof k C) (w : Sorted k C) : CF k C := by
  apply Proves.finite (f:=true)
  apply validProof d w (free k) C (freeOK k)
  intro m h
  cases m with
  | pos a => exact (own (w _ h)).positive h
  | neg a => exact (own (w _ h)).negative h

theorem cut (w : Sorted k C) (e : OK k [] a .fm)
    (p : CF k (neg a::C)) (q : CF k (pos a::C)) : CF k C :=
  eliminate (.cut e (includeCF p) (includeCF q)) w

theorem mix {A B : Br} (w : Sorted k C) (e : OK k [] a .fm)
    (p : CF k (neg a::A)) (q : CF k (pos a::B)) (u : A ⊆ C) (v : B ⊆ C) : CF k C :=
  eliminate (.cut e (.thin (List.cons_subset_cons _ u) (includeCF p))
    (.thin (List.cons_subset_cons _ v) (includeCF q))) w

#print axioms validProof
#print axioms eliminate
#print axioms cut
#print axioms mix
end RichGentzen.Internal
