import LaverEmbeddingPeriods.InverseRange
import LaverEmbeddingPeriods.CriticalOrbit

/-! Propagate both inclusion and range closure at each critical
iterate up to Γ. Nothing here claims the next image rank above Γ
is full. -/
set_option autoImplicit false
open LaverCopy.SetImage
namespace LaverCopy.Traces.Cumulative
universe u
variable {V : Type u} {m : Rel V} {d : V → V → V} {H : V → V}
  {a b c S T A B X Y Γ x y g M N : V} {F f p : V → V}

open Binary

theorem moving (h : Ranks m H S) (os : Ordinal m S)
    (E : Elementary m (H S) M F) (wf : WellFounded m)
    (r : Nat → V) (moved : m (r 0) (F (r 0)))
    (n : Nat) (low : ∀ i, i≤n → m (r i) S)
    (next : ∀ i, i<n → F (r i)=r (i+1)) :
    m (r n) (F (r n)) := by
  induction n with
  | zero => exact moved
  | succ n ih =>
    have prev := ih (fun i hi => low i (Nat.le_succ_of_le hi))
      (fun i hi => next i (Nat.lt_succ_of_lt hi))
    rw [next n (Nat.lt_succ_self n)] at prev
    have q := (E.member (h.contains os wf _ (low _ (Nat.le_succ n)))
      (h.contains os wf _ (low _ (Nat.le_refl _)))).mp prev
    rwa [next n (Nat.lt_succ_self n)] at q

theorem relative_chain (wf : WellFounded m) (ext : Ext m) (dbl : Double m d)
    (h : Ranks m H S) (os : Ordinal m S)
    (tr : Transitive m M) (pairs : Paired m d M)
    (closed : Closed m M Γ) (E : Elementary m (H S) M F)
    (commute : ∀ c, m c S → Relative m M (H (F c)) (F (H c)))
    (r : Nat → V) (moved : m (r 0) (F (r 0))) (fixed : ∀ x, m x (r 0) → F x=x)
    (n : Nat) (low : ∀ i, i≤n → m (r i) S)
    (size : ∀ i, i≤n → Sub m (r i) Γ)
    (next : ∀ i, i<n → F (r i)=r (i+1)) :
    Live m (r n) ∧ Elementary m (H (r n)) (F (H (r n))) id ∧
    LevelBound m d (H S) (H (r n)) (r n) ∧
    (0<n → m (H (r n)) M ∧ Images m M (H (r n))) := by
  have src := h.trans os
  induction n with
  | zero =>
    have z := low 0 (Nat.le_refl _)
    have hz := h.contains os wf _ z
    have az := h.1.above z
    have held := fixed_pointwise h os wf ext tr E
      (fun c cs => (commute c cs).sub) z fixed
    exact ⟨critical_live E src tr hz moved fixed,
      make_id (small_set E src tr az) held,
      start_bound E ext dbl src tr hz moved fixed az
        ((h.cut os z).trans (os.child z)) held,fun bad => False.elim (Nat.lt_irrefl _ bad)⟩
  | succ n ih =>
    obtain ⟨live,prev,front,_⟩ := ih (fun i hi => low i (Nat.le_succ_of_le hi))
      (fun i hi => size i (Nat.le_succ_of_le hi))
      (fun i hi => next i (Nat.lt_succ_of_lt hi))
    have old := low n (Nat.le_succ n)
    have new := low (n+1) (Nat.le_refl _)
    have oldS := h.contains os wf _ old
    have oldH := h.1.above old
    have sharp := front.lift E ext dbl src tr oldS oldH
    have real := commute _ old
    have hit := E.1 _ oldS
    have fresh := live_image E src tr oldS live
    have step := next n (Nat.lt_succ_self n)
    rw [step] at sharp real hit fresh
    obtain ⟨inside,eq,all⟩ := fill_rank wf ext dbl tr pairs closed
      (size _ (Nat.le_refl _)) (os.child new) (h.cut os new) hit real sharp
    have hm := E.1 _ oldH
    rw [eq] at prev sharp hm
    have cover := E.lift_inside ext dbl src tr oldH (h.1.above new) prev
    rw [eq] at cover
    exact ⟨fresh,cover,rehouse dbl tr pairs hit inside all sharp,fun _ => ⟨hm,all⟩⟩

#print axioms moving
#print axioms relative_chain
#check relative_chain

end LaverCopy.Traces.Cumulative
