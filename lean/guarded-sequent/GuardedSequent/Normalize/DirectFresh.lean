import GuardedSequent.Normalize.DirectProof
/-! Transport is indexed by the input names. The negative universal
asks the output machine for a new name only when a neutral demands it. -/
namespace RichGentzen.Direct
open Signed
open Internal (paint opened room)
variable {k i n : Nat} {C B : Br} {a t : E} {ρ η : Env k} {h : Table} {p : CutTree}

theorem reopen (r : Ready ρ) (n : Nat) (u : Allowed k i) :
    ∃ η : Env k, Ready η ∧ (∀ t j, j < n → ρ t j = η t j) ∧ η i n = u.val ∧ visible η = set (visible ρ) i n (name i u.val) := by
  let q : Env k := fun t j => if h : t = i then if j = n then h.symm ▸ u.val else ρ t j else ρ t j
  refine ⟨q,?_,?_,?_,?_⟩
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

  · funext t j
    by_cases g : t = i
    · subst t
      by_cases e : j = n <;> simp [visible,q,set,e]
    · simp [visible,q,set,g]

theorem Holds.transport (w : Holds ρ h C B) (d : bound C ≤ n)
    (e : ∀ s j, j < n → ρ s j = η s j) : Holds η h C B := by
  induction C with
  | nil => simp [Holds]
  | cons m C ih =>
    have b : bound C ≤ n := by cases m <;> simp only [bound] at d <;> omega
    intro f y
    rcases List.mem_cons.mp y with rfl|l
    · have u := w _ List.mem_cons_self
      cases f with
      | pos a | neg a =>
        simp only [bound] at d
        have l := localNames a (padded k) (fun s j g => e s j (by omega))
        simpa only [atSign,truth,l] using u
    · exact ih (fun _ v => w _ (List.mem_cons_of_mem _ v)) b f l

theorem validFresh (m : neg (.all i a) ∈ C) (d : bound C ≤ n)
    (b : i < k) (e : OK k [i] a .fm)
    (w : Valid k (neg (E.plug (.p i n) 0 a)::C) p) : Valid k C (.fresh i a n p) := by
  intro ρ B h r g
  let f := fun t => R.suspend p (set (visible ρ) i n t) h (neg (E.plug (.p i n) 0 a))
  refine Pole.go (b:=.app (.family f) (h (neg (.all i a)))) rfl
    (((truth ρ (.all i a)).pos ⟨f,rfl,?_⟩).run (g _ m))
  intro u
  obtain ⟨η,l,y,j,s⟩ := reopen r n u
  have v := w.conclude l (g.transport d y)
  unfold truth at v
  rw [instanceAt l _ e (.p b),eval,data,j,s] at v
  have x := localNames a (push ⟨i,u.val⟩ (padded k)) (fun t z t' =>
    y t z (Nat.lt_of_lt_of_le t' (room m d)))
  rw [←x] at v
  exact v

theorem validAllT (m : pos (.all i a) ∈ C) (e : OK k [i] a .fm)
    (u : OK k [] t (.obj i)) (w : Valid k (pos (E.plug t 0 a)::C) p) :
    Valid k C (.allT i a t p) := by
  intro ρ B h r g
  obtain ⟨v,b,s,j⟩ := value r (padded k) u
  refine Pole.go (b:=runRule (visible ρ) h (.allT i a t p)) rfl (w _ _ _ r (g.cons ?_))
  change (eval ρ (padded k) (E.plug t 0 a)).2.P B
    (.inst (paint (visible ρ) t) (h (pos (.all i a))))
  rw [instanceAt r _ e u,b,j]
  exact F.P.inst (α:=Allowed k i) (tag:=fun z => name i z.val)
    (A:=fun z => (eval ρ (push ⟨i,z.val⟩ (padded k)) a).2) (g _ m) ⟨v,s⟩

end RichGentzen.Direct
