import PrimitiveDescent.Internal.PRDescentTypes

/-! Source-variable elimination in an age-pinned positive hit.
    These lemmas use the exact physical link (including the colour test).
    The argument at age zero stays at zero; the producer handle at i+1
    moves to i+z. It is not necessary to move this operand across an
    unpinned shift. -/
namespace Aperture.Graded.PrimitiveDescent.Types
variable {g d : Nat} (S : Shapes d) {c z i : Nat} {a t u v : S.T}

theorem pinNewest (hc : c ≠ 0) (z : Nat) (r : Bool) :
    Link.get r (c-1) (pin c z) 0 = some 0 := by
  simp [pin,hc,Link.get]

theorem pinOlder (hc : c ≠ 0) (hz : z ≠ 0) (i : Nat) :
    Link.get false c (pin c z) (i+1) = some (i+z) ∧
    Link.get true c (pin c z) (i+z) = some (i+1) := by
  cases z with
  | zero => contradiction
  | succ z => simp [pin,hc,Link.get,show ¬ i + z < z from by omega,Nat.add_assoc]

theorem forwardBoth (hc : c ≠ 0) (hz : z ≠ 0)
    (t0 : S.head t = .tagged c (i+1) a) (u0 : S.head u = .tagged c (i+z) a) :
    Move S d (pin c z) false t u ∧ Move S d (pin c z) true u t :=
  ⟨.tagged t0 u0 (pinOlder hc hz i).1 (fun _ => pinNewest hc z false),
   .tagged u0 t0 (pinOlder hc hz i).2 (fun _ => pinNewest hc z true)⟩

/-- A forwarded positive variable: v is the marked atom at the
    specialization site; t the frozen atom in its payload; u the
    same variable on the target stack. -/
theorem forwardCard {w : Raw.Stencil g} (hit : Raw.decide w = .hit c)
    (hc : c ≠ 0) (hz : z ≠ 0) (v0 : S.head v = .tagged c z t)
    (t0 : S.head t = .tagged c (i+1) a) (u0 : S.head u = .tagged c (i+z) a) :
    Card S w z false v u ∧ Card S w z true u v :=
  ⟨.load hit (fun _ => hz) v0 (forwardBoth S hc hz t0 u0).1,
   .store hit (fun _ => hz) v0 (forwardBoth S hc hz t0 u0).2⟩

theorem forwardZero {w : Raw.Stencil g} (hit : Raw.decide w = .hit 0)
    (v0 : S.head v = .tagged 0 z t) (t0 : S.head t = .tagged 0 i a)
    (u0 : S.head u = .tagged 0 (i+z) a) :
    Card S w z false v u ∧ Card S w z true u v := by
  have x : Move S d (pin 0 z) false t u :=
    .tagged t0 u0 (by simp [pin,Link.get]) (fun h => False.elim (h rfl))
  have y : Move S d (pin 0 z) true u t :=
    .tagged u0 t0 (by simp [pin,Link.get,show ¬ i + z < z from by omega])
      (fun h => False.elim (h rfl))
  exact ⟨.load hit (fun h => False.elim (h rfl)) v0 x,
         .store hit (fun h => False.elim (h rfl)) v0 y⟩

/-- A positive leaf exposed at a freshly replayed argument. The
    transported producer cannot be the stale middle letter. -/
theorem replayBoth (c i : Nat)
    (t0 : S.head t = .tagged c (i+2) a) (u0 : S.head u = .tagged c (i+1) a) :
    Move S d (gap 1) true t u ∧ Move S d (gap 1) false u t := by
  constructor
  · apply Move.tagged t0 u0 <;> simp [gap,Link.get]
  · apply Move.tagged u0 t0 <;> simp [gap,Link.get]

#print axioms forwardCard
#print axioms forwardZero
#print axioms replayBoth
end Aperture.Graded.PrimitiveDescent.Types
