import GradedClocks.ClosedOpening.Numerical.Invariant

/-! Exhaustive semantic cases of the literal finite Build selector,
including the exact syntactic goal/interface data for each child. -/
set_option autoImplicit false
namespace Aperture.Graded.Port.Numerical
open Aperture.Graded.Raw

inductive BuildCase (n d : Nat) (q : Plan) : Move → Prop where
  | pick (j : Nat) (h : q.has j) : BuildCase n d q (.pick j)
  | bind (t : Plan) (fuel : 0<q.fuel) (mask : q.base=true→q.goal.plain)
      (child : q.childBind = some t) (valid : t.valid n d = true) :
      BuildCase n d q (.bind t)
  | feed (a : Form) (fuel : 0<q.fuel) (mask : q.base=true→q.goal.plain)
      (left : (q.child (.arr a q.goal)).valid n d = true) (right : (q.child a).valid n d = true) :
      BuildCase n d q (.feed (q.child (.arr a q.goal)) (q.child a))
  | «seal» (f a b : Form) (fuel : 0<q.fuel) (mask : q.base=true→q.goal.plain)
      (body : f.body=some b) (valid : (q.child f).valid n d = true)
      (sealOK : q.canSeal n d f a b = true) (height : b.wire.height ≤ d) :
      BuildCase n d q (.seal (q.child f) ⟨d,b.wire,height⟩)
  | replay (f b : Form) (fuel : 0<q.fuel) (mask : q.base=true→q.goal.plain)
      (body : f.body=some b) (valid : (q.child f).valid n d = true)
      (replayOK : q.canReplay f b = true) :
      BuildCase n d q (.replay (q.child f))

theorem rawNonPick {q : Plan} {d a l : Nat} {raw : Action Nat Nat}
    (eq : (Graded.clock 0 d).select q.fuel l a = raw) (notPick : ∀ j, raw ≠ .pick j) :
    0 < q.fuel := by
  apply Classical.byContradiction
  intro h
  have e : q.fuel=0 := by omega
  rw [e] at eq
  exact notPick _ eq.symm

theorem maskNonPick {q : Plan} {n d : Nat} {raw : Action Nat Nat}
    (good : q.enabled n d raw = true) (notPick : ∀ j,raw≠.pick j) :
    q.base=true→q.goal.plain := by
  intro b
  unfold Plan.enabled at good
  simp only [Bool.and_eq_true] at good
  have valid := good.1
  have nf : q.goal.flat=false := by
    cases raw with
    | pick j => exact False.elim (notPick j rfl)
    | _ => simpa [b] using good.2
  unfold Plan.valid at valid
  simp only [Bool.and_eq_true] at valid
  simpa [b,nf] using valid.1.2
  all_goals exact fun i e=>notPick i e

theorem buildCases {q : Plan} {n d a : Nat} {move : Move}
    (e : q.build n d q.pool.length a = some move) : BuildCase n d q move := by
  unfold Plan.build at e
  dsimp only at e
  split at e
  · rename_i good
    simp only [Bool.and_eq_true,decide_eq_true_eq,true_and] at good
    generalize eq : (Graded.clock 0 d).select q.fuel q.pool.length a = raw at e good
    have pos (h : ∀ j,raw ≠ .pick j) := rawNonPick eq h
    have mask (h : ∀ j,raw ≠ .pick j) := maskNonPick good h
    cases raw with
    | pick j =>
      rw [Plan.choice] at e
      split at e
      · rename_i h
        cases e
        exact .pick j (q.matching.mp h)
      · contradiction
    | bind p =>
      simp only [Plan.choice,Option.bind_eq_bind] at e
      cases h : q.childBind with
      | none => simp [h] at e
      | some t =>
        simp only [h,Option.bind] at e
        split at e
        · rename_i v
          cases e
          exact .bind t (pos (by intro j; simp)) (mask (by intro j; simp)) h v
        · contradiction
    | feed p r =>
      simp only [Plan.choice] at e
      split at e
      · rename_i h
        cases e
        have v := Bool.and_eq_true_iff.mp h
        exact .feed _ (pos (by intro j; simp)) (mask (by intro j; simp)) v.1 v.2
      · contradiction
    | «seal» p w =>
      simp only [Plan.choice,Option.bind_eq_bind] at e
      generalize Form.get d (d+1) (a/5) = fy at e
      obtain ⟨f,y⟩ := fy
      cases h : f.body with
      | none => simp [h] at e
      | some b =>
        simp only [h,Option.bind] at e
        split at e
        · rename_i h'
          split at e
          · rename_i height
            cases e
            have v := Bool.and_eq_true_iff.mp h'
            exact .seal f _ b (pos (by intro j; simp)) (mask (by intro j; simp)) h v.1 v.2 height
          · contradiction
        · contradiction
    | replay p =>
      simp only [Plan.choice,Option.bind_eq_bind] at e
      generalize Form.get d (d+1) (a/5) = fy at e
      obtain ⟨f,y⟩ := fy
      cases h : f.body with
      | none => simp [h] at e
      | some b =>
        simp only [h,Option.bind] at e
        split at e
        · rename_i h'
          cases e
          have v := Bool.and_eq_true_iff.mp h'
          exact .replay f b (pos (by intro j; simp)) (mask (by intro j; simp)) h v.1 v.2
        · contradiction
  · contradiction

#print axioms buildCases
end Aperture.Graded.Port.Numerical
