import GradedClocks.Internal.ApertureTierScan

/-! Garbage-preserving type envelopes for the literal request scan.
The shadow of a positive operand keeps exactly its old binder. -/
namespace Aperture.Tier.Scan

def shadow : Nat → Ty → Ty
  | 0, u => u
  | k+1, u => .all k u

def paint : Ty → Ty
  | .ground => .ground
  | .var i => .var i
  | .arr u v => .arr (paint u) (paint v)
  | .all k u => .all k (paint u)
  | .app k f u => .arr (.app k f (paint u)) (shadow k (paint u))

/-- A painted neutral keeps its operand on the right; arbitrary additional
right branches are allowed after a redex on the left has been contracted. -/
inductive Coat : Ty → Ty → Prop where
  | ground : Coat .ground .ground
  | var (i) : Coat (.var i) (.var i)
  | arr {u u' v v'} : Coat u u' → Coat v v' → Coat (.arr u v) (.arr u' v')
  | all (k) {u u'} : Coat u u' → Coat (.all k u) (.all k u')
  | app (k f) {u u'} : Coat u u' → Coat (.app k f u) (.arr (.app k f u') (shadow k u'))
  | extra {u u'} (w) : Coat u u' → Coat u (.arr u' w)

variable {a a' u u' v v' : Ty} {H j c k f : Nat}

theorem painted (u : Ty) : Coat u (paint u) := by
  induction u with
  | ground => exact .ground
  | var i => exact .var i
  | arr _ _ x y => exact .arr x y
  | all k _ x => exact .all k x
  | app k f _ x => exact .app k f x

theorem Coat.le (h : Coat u u') : ht u ≤ ht u' := by
  induction h <;> simp only [ht] <;> omega

theorem paint_le (u : Ty) : ht (paint u) ≤ 2 * ht u := by
  induction u with
  | app k f u ih =>
    cases k <;> simp only [ht,paint,shadow] <;> omega
  | _ => simp only [ht,paint] <;> omega

theorem rename_shadow (r : Rename) (k : Nat) (u : Ty) :
    rename r (shadow k u) = shadow k (rename (under r k) u) := by
  cases k <;> rfl

theorem Coat.ren (h : Coat u u') (r : Rename) : Coat (rename r u) (rename r u') := by
  induction h generalizing r with
  | ground => exact .ground
  | var i => exact .var _
  | arr _ _ x y => exact .arr (x r) (y r)
  | all k _ x => exact .all k (x _)
  | app k f _ x =>
    rw [rename,rename,rename,rename_shadow]
    exact .app _ _ (x _)
  | extra w _ x => exact .extra _ (x r)

theorem Coat.op (p : Coat a a') (j k : Nat) : Coat (operand j k a) (operand j k a') :=
  p.ren _

theorem Coat.argOp (p : Coat a a') (j k : Nat) :
    Coat (argOperand j a k) (argOperand j a' k) := by
  cases k
  · exact p
  · exact p.op _ _

theorem instArr : inst j c a (.arr u v) = .arr (inst j c a u) (inst j c a v) := by
  cases j <;> rfl

theorem instAll : inst j c a (.all k u) =
    .all k (inst j (raised j c k) (operand j k a) u) := by
  cases j <;> rfl

def plugAt : Nat → Ty → Ty → Ty
  | 0 => fun p _ => p
  | j+1 => fun p v => inst j 0 v p

def lowerScan : Nat → Ty → Ty → Nat
  | 0 => fun _ _ => 0
  | j+1 => scan j 0

theorem instApp : inst j c a (.app k f u) =
    (let t := inst j (localCut j c k) (argOperand j a k) u
     if j = k+1 ∧ c = f then plugAt j a t
     else .app k (if j = k+1 then lower c f else f) t) := by
  cases j <;> simp [inst,splice,plugAt]
  split <;> simp_all

theorem instShadow : inst j c a (shadow k u) =
    shadow k (inst j (localCut j c k) (argOperand j a k) u) := by
  cases k <;> cases j <;> rfl

theorem scanArr : scan j c a (.arr u v) = max (cost j c a (.arr u v))
    (max (scan j c a u) (scan j c a v)) := by cases j <;> rfl

theorem scanAll : scan j c a (.all k u) = max (cost j c a (.all k u))
    (scan j (raised j c k) (operand j k a) u) := by cases j <;> rfl

theorem scanApp : scan j c a (.app k f u) =
    (let z := localCut j c k
     let b := argOperand j a k
     max (cost j c a (.app k f u)) (max (scan j z b u)
       (if j = k+1 ∧ c = f then lowerScan j (inst j z b u) a else 0))) := by
  cases j <;> rfl

theorem bound (p : Coat a a') (q : Coat u u')
    (r : Coat (inst j c a u) (inst j c a' u'))
    (ha : ht a' ≤ H) (hu : ht u' ≤ H) (hr : ht (inst j c a' u') ≤ H) :
    cost j c a u ≤ H :=
  Nat.max_le.mpr ⟨Nat.le_trans p.le ha,Nat.max_le.mpr ⟨Nat.le_trans q.le hu,Nat.le_trans r.le hr⟩⟩

def Covers (j c : Nat) (a a' u u' : Ty) : Prop :=
  Coat (inst j c a u) (inst j c a' u') ∧
    ∀ H, ht a' ≤ H → ht u' ≤ H → ht (inst j c a' u') ≤ H → Req H j c a u

def Level (j : Nat) : Prop := ∀ {c : Nat} {a a' u u' : Ty},
  Coat a a' → Coat u u' → Covers j c a a' u u'

theorem step (down : ∀ k, j = k+1 → Level k) : Level j := by
  intro c a a' u u' p q
  induction q generalizing c a a' with
  | ground =>
    have z : Coat (inst j c a .ground) (inst j c a' .ground) := by
      cases j <;> exact .ground
    refine ⟨z, fun H ah uh rh => ?_⟩
    have m := bound p .ground z ah uh rh
    cases j <;> exact m
  | var i =>
    have z : Coat (inst j c a (.var i)) (inst j c a' (.var i)) := by
      cases j with
      | zero =>
        simp [inst,splice]
        split
        · exact p
        · exact .var _
      | succ j => simp [inst,splice]; exact .var _
    refine ⟨z, fun H ah uh rh => ?_⟩
    have m := bound p (.var i) z ah uh rh
    cases j <;> exact m
  | @arr u u' v v' q s i l =>
    have x := i (c := c) p
    have y := l (c := c) p
    have z : Coat (inst j c a (.arr u v)) (inst j c a' (.arr u' v')) := by
      rw [instArr,instArr]
      exact .arr x.1 y.1
    refine ⟨z, fun H ah uh rh => ?_⟩
    rw [Req,scanArr]
    refine Nat.max_le.mpr ⟨bound p (.arr q s) z ah uh rh, ?_⟩
    rw [instArr] at rh
    simp only [ht] at uh rh
    exact Nat.max_le.mpr ⟨x.2 H ah (by omega) (by omega),y.2 H ah (by omega) (by omega)⟩
  | @all k u u' q i =>
    have x := i (c := raised j c k) (p.op j k)
    have z : Coat (inst j c a (.all k u)) (inst j c a' (.all k u')) := by
      rw [instAll,instAll]
      exact .all _ x.1
    refine ⟨z, fun H ah uh rh => ?_⟩
    rw [Req,scanAll]
    refine Nat.max_le.mpr ⟨bound p (.all k q) z ah uh rh, ?_⟩
    rw [instAll] at rh
    simp only [ht] at uh rh
    exact x.2 H (by simpa using ah) (by omega) (by omega)
  | @extra u u' w _ i =>
    have x := i (c := c) p
    constructor
    · rw [instArr]
      exact .extra _ x.1
    · intro H ah uh rh
      rw [instArr] at rh
      simp only [ht] at uh rh
      exact x.2 H ah (by omega) (by omega)
  | @app k f u u' q i =>
    have x := i (c := localCut j c k) (p.argOp j k)
    let v' := inst j (localCut j c k) (argOperand j a' k) u'
    have z : Coat (inst j c a (.app k f u))
        (inst j c a' (.arr (.app k f u') (shadow k u'))) := by
      rw [instArr,instApp,instApp,instShadow]
      by_cases e : j = k+1 ∧ c = f
      · simp only [e,ite_true]
        obtain ⟨rfl,rfl⟩ := e
        exact .extra _ (@down k rfl 0 _ _ _ _ x.1 p).1
      · simp only [e,ite_false]
        exact .app _ _ x.1
    refine ⟨z, fun H ah uh rh => ?_⟩
    rw [Req,scanApp]
    refine Nat.max_le.mpr ⟨bound p (.app k f q) z ah uh rh, Nat.max_le.mpr ⟨?_,?_⟩⟩
    · rw [instArr,instShadow] at rh
      have sg : ht v' ≤ ht (shadow k v') := by cases k <;> simp [shadow,ht]
      simp only [ht] at uh rh
      exact x.2 H (by simpa using ah) (by omega) (by unfold v' at sg; omega)
    · by_cases e : j = k+1 ∧ c = f
      · rw [instArr,instApp,instShadow] at rh
        simp only [e,ite_true] at rh ⊢
        have sg : ht v' ≤ ht (shadow k v') := by cases k <;> simp [shadow,ht]
        unfold v' at sg
        obtain ⟨rfl,rfl⟩ := e
        simp only [ht,plugAt,true_and,ite_true] at rh
        exact (@down k rfl 0 _ _ _ _ x.1 p).2 H (by omega) ah (by omega)
      · simp [e]

theorem level (j : Nat) : Level j := by
  induction j with
  | zero => exact step (fun _ e => by contradiction)
  | succ j ih =>
    apply step
    intro k e
    have z : j = k := Nat.succ.inj e
    subst k; exact @ih

def ceiling (j c : Nat) (a u : Ty) := cost j c (paint a) (paint u)

theorem scan_le (j c : Nat) (a u : Ty) : scan j c a u ≤ ceiling j c a u :=
  (@level j c _ _ _ _ (painted a) (painted u)).2 _
    (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
    (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))

/-- Example at the particular type request, not the entire typed term. -/
theorem captureCovered : scan 2 0 Capture4.a Capture4.u = 13 ∧
    ceiling 2 0 Capture4.a Capture4.u = 15 := ⟨rfl,rfl⟩

end Aperture.Tier.Scan
