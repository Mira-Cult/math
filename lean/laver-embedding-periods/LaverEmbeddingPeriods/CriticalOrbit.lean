import LaverEmbeddingPeriods.LevelMotion
import LaverEmbeddingPeriods.CriticalRegular

/-! March a finite proper orbit. At every stage the *whole* new
ambient-domain function test is available, not just the images of
functions at the preceding stage. -/
set_option autoImplicit false
open LaverCopy.SetImage
namespace LaverCopy.Traces.Cumulative
universe u
variable {V : Type u} {m : Rel V} {d : V → V → V} {H : V → V}
  {a b c S T A B x y g : V} {F : V → V}

theorem climb (h : Ranks m H S) (k : Ranks m H T)
    (os : Ordinal m S) (ot : Ordinal m T) (wf : WellFounded m) (ext : Ext m)
    (E : Elementary m (H S) (H T) F) (u : Nat → V) (moved : F (u 0) ≠ u 0)
    (n : Nat) (low : ∀ i, i≤n → m (u i) S) (next : ∀ i, i<n → F (u i)=u (i+1)) :
    m (u n) (F (u n)) := by
  have inS (i : Nat) (hi : i≤n) := h.contains os wf _ (low i hi)
  induction n with
  | zero =>
    exact (E.rise (h.trans os) (k.trans ot) wf ext (inS 0 (Nat.le_refl _))
      (os.child (low 0 (Nat.le_refl _)))).resolve_left moved
  | succ n ih =>
    have prev := ih (fun i hi => low i (Nat.le_succ_of_le hi))
      (fun i hi => next i (Nat.lt_succ_of_lt hi))
      (fun i hi => inS i (Nat.le_succ_of_le hi))
    rw [next n (Nat.lt_succ_self n)] at prev
    have q := (E.member (inS n (Nat.le_succ n)) (inS (n+1) (Nat.le_refl _))).mp prev
    rwa [next n (Nat.lt_succ_self n)] at q

theorem proper (os : Ordinal m S) (u : Nat → V)
    (n : Nat) (low : ∀ i, i≤n → m (u i) S)
    (up : ∀ i, i<n → m (u i) (u (i+1))) : ∀ i, i<n → m (u i) (u n) := by
  induction n with
  | zero => exact fun _ q => False.elim (Nat.not_lt_zero _ q)
  | succ n ih =>
    have last := up n (Nat.lt_succ_self n)
    intro i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|lt
    · exact last
    · have prev := ih (fun j hj => low j (Nat.le_succ_of_le hj))
        (fun j hj => up j (Nat.lt_succ_of_lt hj)) i lt
      exact (os.child (low _ (Nat.le_refl _))).1 _ last _ prev

theorem all_tall (h : Ranks m H S) (os : Ordinal m S)
    (wf : WellFounded m) (ext : Ext m) (dbl : Double m d) (tgt : Transitive m T)
    (inclS : Sub m (H S) T) (E : Elementary m (H S) T F)
    (u : Nat → V) (moved : m (u 0) (F (u 0))) (fixed : ∀ x, m x (u 0) → F x=x)
    (n : Nat) (low : ∀ i, i≤n → m (u i) S)
    (next : ∀ i, i<n → F (u i)=u (i+1)) :
    TallIn m d (H S) (u n) := by
  induction n with
  | zero =>
    have z := low 0 (Nat.le_refl _)
    exact TallIn.initial E ext dbl (h.trans os) tgt (h.contains os wf _ z)
      (os.child z) moved fixed
  | succ n ih =>
    have prev := ih (fun i hi => low i (Nat.le_succ_of_le hi))
      (fun i hi => next i (Nat.lt_succ_of_lt hi))
    have p := prev.lift E ext dbl (h.trans os) tgt
      (h.contains os wf _ (low n (Nat.le_succ n)))
    rw [next n (Nat.lt_succ_self n)] at p
    exact p.lower inclS

#print axioms climb
#print axioms proper
#print axioms all_tall
#check all_tall

end LaverCopy.Traces.Cumulative
