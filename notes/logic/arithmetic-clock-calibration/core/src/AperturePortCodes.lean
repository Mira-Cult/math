import AperturePortWindow

/-! Strict linearity on all codes, not just an enumerated subset.
The recoding is PR; the map to canonical codes uses existence. -/
namespace Aperture.PositivePort
open Bridge Code Batch
variable {p : PR 3}

structure Laws (p : PR 3) : Prop where
  irreflexive : ∀ x, ¬ E p x x
  trans : ∀ {x y z}, E p x y → E p y z → E p x z
  linear : ∀ x y, x = y ∨ E p x y ∨ E p y x

theorem windowBound (l : Laws p) (n : Nat) : ∃ s, Complete p n s := by
  have extend (a : Nat → Nat → Prop) (h : ∀ i < n+1, ∃ t, a i t) :
      ∃ s, ∀ i < n+1, ∃ t < s+1, a i t := by
    suffices ∀ m ≤ n+1, ∃ s, ∀ i < m, ∃ t < s+1, a i t from this _ (Nat.le_refl _)
    intro m
    induction m with
    | zero => exact fun _ => ⟨0,fun _ e => (Nat.not_lt_zero _ e).elim⟩
    | succ m ih =>
      intro e
      obtain ⟨s,u⟩ := ih (by omega)
      obtain ⟨t,v⟩ := h m e
      refine ⟨max s t,fun i b => ?_⟩
      by_cases z : i = m
      · subst i; exact ⟨t,by omega,v⟩
      obtain ⟨x,y,q⟩ := u i (by omega)
      exact ⟨x,by omega,q⟩
  let P (i j t : Nat) := j < i → eval3 p t j i = 1 ∨ eval3 p t i j = 1
  have m : ∀ i < n+1, ∃ s, ∀ j < n+1, ∃ t < s+1, P i j t := by
    intro i _
    refine extend (P i) ?_
    intro j _
    rcases l.linear j i with e|⟨t,v⟩|⟨t,v⟩
    · exact ⟨0,fun h => False.elim (by omega)⟩
    · exact ⟨t,fun _ => Or.inl v⟩
    · exact ⟨t,fun _ => Or.inr v⟩
  obtain ⟨u,w⟩ := extend (fun i s => ∀ j < n+1, ∃ t < s+1, P i j t) m
  refine ⟨u,fun i hi j hj => ?_⟩
  obtain ⟨s,hs,v⟩ := w i hi
  obtain ⟨t,ht,r⟩ := v j (by omega)
  exact ⟨t,by omega,r hj⟩

theorem firstStage (l : Laws p) (n : Nat) : ∃ s, First p n s := by
  obtain ⟨s,e⟩ := windowBound l n
  induction s using Nat.strongRecOn with
  | ind s ih =>
    by_cases q : ∀ t < s, ¬ Complete p n t
    · exact ⟨s,e,q⟩
    obtain ⟨u,h⟩ := Classical.not_forall.mp q
    obtain ⟨r,b⟩ := Classical.not_imp.mp h
    exact ih u r (Classical.byContradiction b)

theorem stageLe {i j s t} (a : First p i s) (b : First p j t) (e : i ≤ j) : s ≤ t :=
  Nat.le_of_not_gt fun l => a.2 t l fun v q => b.1 v (by omega)

noncomputable def mark (l : Laws p) (i : Nat) := encode i (Classical.choose (firstStage l i))

theorem named (l : Laws p) (i : Nat) :
    Valid p (mark l i) ∧ (decode (mark l i)).1 = i := by
  unfold Valid mark
  rw [decoded]
  exact ⟨Classical.choose_spec (firstStage l i),rfl⟩

theorem canonical {b a : Nat} (h : Valid p b) (k : Valid p a)
    (e : (decode b).1 = (decode a).1) : b = a := by
  have q := Nat.le_antisymm (stageLe h k (Nat.le_of_eq e)) (stageLe k h (Nat.le_of_eq e.symm))
  exact (encoded b).symm.trans ((show encode (decode b).1 (decode b).2 = encode (decode a).1 (decode a).2 by rw [e,q]).trans (encoded a))

theorem increasing (l : Laws p) {i j} (e : i < j) : mark l i < mark l j := by
  have q := stageLe (Classical.choose_spec (firstStage l i)) (Classical.choose_spec (firstStage l j))
    (Nat.le_of_lt e)
  unfold mark Batch.encode
  let a := Classical.choose (firstStage l i)
  let b := Classical.choose (firstStage l j)
  change a ≤ b at q
  have h := triMono (i+a+1) (j+b) (by omega)
  rw [tri] at h
  change tri (i+a)+a < tri (j+b)+b
  omega

theorem stageFits (a : Nat) : (decode a).2 ≤ a := by
  have q := encoded a
  unfold Batch.encode at q
  omega

theorem bounded (l : Laws p) {b a : Nat} (h : Valid p b) (k : Valid p a)
    (e : E p (decode b).1 (decode a).1) :
    ∃ t ≤ b+a, eval3 p t (decode b).1 (decode a).1 = 1 := by
  have l1 := stageFits a
  have l2 := stageFits b
  have z : ¬ E p (decode a).1 (decode b).1 :=
    fun d => l.irreflexive _ (l.trans e d)
  rcases Nat.lt_trichotomy (decode b).1 (decode a).1 with y|y|y
  · obtain ⟨t,s,g⟩ := k.1 _ (Nat.lt_succ_self _) _ y
    exact ⟨t,by omega,g.resolve_right fun r => z ⟨t,r⟩⟩
  · rw [y] at e; exact (l.irreflexive _ e).elim
  · obtain ⟨t,s,g⟩ := h.1 _ (Nat.lt_succ_self _) _ y
    exact ⟨t,by omega,g.resolve_left fun r => z ⟨t,r⟩⟩

end Aperture.PositivePort

namespace Aperture.PositivePort
open Bridge Code Batch
variable {p : PR 3}

def Step (p : PR 3) (b a : Nat) :=
  (¬ Valid p b ∧ ¬ Valid p a ∧ b < a) ∨ (¬ Valid p b ∧ Valid p a) ∨
    (Valid p b ∧ Valid p a ∧ E p (decode b).1 (decode a).1)

theorem evPort (p : PR 3) (b a : Nat) :
    test (comparator p) b a =
      if unary (flag p) a = 0 then
        if unary (flag p) b = 0 then (if b < a then 1 else 0) else 0
      else
        if unary (flag p) b = 0 then 1 else
          if eval3 p (test (witness p) b a) (decode b).1 (decode a).1 = 1 then 1 else 0 := by
  simp only [test,comparator,port,runChoose,runEq,runLt,runOne,runInc,evInvoke,runFirst,
    evZero,evProj]
  rfl

theorem binary (p : PR 3) (b a : Nat) :
    test (comparator p) b a = 0 ∨ test (comparator p) b a = 1 := by
  rw [evPort]
  repeat' first | split | exact Or.inl rfl | exact Or.inr rfl

theorem standard (l : Laws p) (b a : Nat) : test (comparator p) b a = 1 ↔ Step p b a := by
  rw [evPort,Step]
  by_cases h : Valid p a
  · rw [ite_eq_right ((liveCode _ _).mpr h)]
    by_cases g : Valid p b
    · rw [ite_eq_right ((liveCode _ _).mpr g)]
      simp only [g,h,not_true_eq_false,false_and,false_or,true_and]
      split
      next e => exact ⟨fun _ => ⟨_,e⟩,fun _ => rfl⟩
      next e => exact ⟨fun t => (nomatch t),fun f => (e (obtains p b a (bounded l g h f))).elim⟩
    · have z := Classical.byContradiction fun e => g ((liveCode _ _).mp e)
      rw [ite_eq_left z]
      simp [g,h]
  · have z := Classical.byContradiction fun e => h ((liveCode _ _).mp e)
    rw [ite_eq_left z]
    by_cases g : Valid p b
    · rw [ite_eq_right ((liveCode _ _).mpr g)]; simp [g,h]
    · have v := Classical.byContradiction fun e => g ((liveCode _ _).mp e)
      rw [ite_eq_left v]
      simp [g,h]

theorem realizes (l : Laws p) (y x : Nat) :
    test (comparator p) (mark l y) (mark l x) = 1 ↔ E p y x := by
  rw [standard l]
  simp only [Step,(named l _).1,(named l _).2,not_true_eq_false,false_and,false_or,true_and]

theorem irreflexive (l : Laws p) (x : Nat) : test (comparator p) x x ≠ 1 := by
  rw [Ne,standard l]
  simp [Step,l.irreflexive]

theorem transitive (l : Laws p) {x y z : Nat}
    (a : test (comparator p) x y = 1) (b : test (comparator p) y z = 1) :
    test (comparator p) x z = 1 := by
  rw [standard l] at a b ⊢
  rcases a with ⟨s,t,u⟩|⟨s,t⟩|⟨s,t,u⟩ <;>
    rcases b with ⟨v,w,a⟩|⟨v,w⟩|⟨v,w,a⟩ <;> try contradiction
  · exact Or.inl ⟨s,w,Nat.lt_trans u a⟩
  · exact Or.inr (Or.inl ⟨s,w⟩)
  · exact Or.inr (Or.inl ⟨s,w⟩)
  · exact Or.inr (Or.inr ⟨s,w,l.trans u a⟩)

theorem linear (l : Laws p) (x y : Nat) :
    x = y ∨ test (comparator p) x y = 1 ∨ test (comparator p) y x = 1 := by
  rw [standard l,standard l]
  by_cases u : Valid p x <;> by_cases v : Valid p y
  · rcases l.linear (decode x).1 (decode y).1 with e|e|e
    · exact Or.inl (canonical u v e)
    · exact Or.inr (Or.inl (Or.inr (Or.inr ⟨u,v,e⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨v,u,e⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨v,u⟩)))
  · exact Or.inr (Or.inl (Or.inr (Or.inl ⟨u,v⟩)))
  · rcases Nat.lt_trichotomy x y with e|e|e
    · exact Or.inr (Or.inl (Or.inl ⟨u,v,e⟩))
    · exact Or.inl e
    · exact Or.inr (Or.inr (Or.inl ⟨v,u,e⟩))

end Aperture.PositivePort
