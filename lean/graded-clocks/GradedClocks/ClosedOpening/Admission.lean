import GradedClocks.ClosedOpening.FastCheck
namespace Aperture.Graded.Port
open Aperture.Graded.Raw
set_option autoImplicit false
set_option linter.unusedSimpArgs false
variable {m : Nat}
namespace Form
theorem raiseFits {a : Form} {n : Nat} (h : a.fits n) : a.raise.fits (n+1) := by
  induction a with
  | out=>rfl
  | slot i=>exact decide_eq_true (Nat.succ_lt_succ (of_decide_eq_true h))
  | arr a b ia ib=>exact (Bool.and_eq_true _ _).mpr ⟨ia ((Bool.and_eq_true _ _).mp h).1,ib ((Bool.and_eq_true _ _).mp h).2⟩
  | closed | fold=>exact h

theorem raiseLevel (a : Form) : a.raise.level=a.level := by induction a <;> simp_all [raise,level]
theorem raisePlain (a : Form) : a.raise.plain=a.plain := by induction a <;> simp_all [raise,plain]
theorem raiseFlat (a : Form) : a.raise.flat=a.flat := by cases a <;> rfl

theorem plugFits {a b : Form} {n : Nat} (hb : b.fits 1) (ha : a.fits n) : (Form.plug a b).fits n := by
  induction b with
  | out=>rfl
  | slot i=>exact ha
  | arr x y ix iy=>exact (Bool.and_eq_true _ _).mpr ⟨ix ((Bool.and_eq_true _ _).mp hb).1,iy ((Bool.and_eq_true _ _).mp hb).2⟩
  | closed | fold=>exact hb

theorem plugLevel {a b : Form} (ha : a.level≤m) (hb : b.level≤m) : (Form.plug a b).level≤m := by
  induction b with
  | out=>exact Nat.zero_le _
  | slot=>exact ha
  | arr x y ix iy=>
    exact Nat.max_le.mpr ⟨ix (Nat.le_trans (Nat.le_max_left ..) hb),iy (Nat.le_trans (Nat.le_max_right ..) hb)⟩
  | closed | fold=>exact hb

theorem plugPlain {a b : Form} (ha : a.plain) (hb : b.plain) : (Form.plug a b).plain := by
  induction b with
  | out=>rfl
  | slot=>exact ha
  | arr x y ix iy=>exact (Bool.and_eq_true _ _).mpr ⟨ix ((Bool.and_eq_true _ _).mp hb).1,iy ((Bool.and_eq_true _ _).mp hb).2⟩
  | closed | fold=>contradiction

theorem plugSelf {b : Form} (hb : b.fits 1) : Form.plug (.slot 0) b=b := by
  induction b with
  | out | closed | fold=>rfl
  | slot i=>
    have h : i<1 := of_decide_eq_true hb
    have e : i=0 := by omega
    subst i; rfl
  | arr x y ix iy=>simp only [plug,ix ((Bool.and_eq_true _ _).mp hb).1,iy ((Bool.and_eq_true _ _).mp hb).2]

theorem plainLevel {a : Form} (h : a.plain) : a.level=0 := by
  induction a with
  | out | slot=>rfl
  | arr x y ix iy=>simp [level,ix ((Bool.and_eq_true _ _).mp h).1,iy ((Bool.and_eq_true _ _).mp h).2]
  | closed | fold=>contradiction
end Form

/-- Local valid goal at the actual binder depth and mask. -/
def GoalValid (m z : Nat) (base : Bool) (a : Form) : Prop :=
  a.fits z ∧ a.level≤m ∧ (!base || a.plain || a.flat)=true

theorem GoalValid.arr {m z : Nat} {base : Bool} {a b : Form}
    (ha : GoalValid m z base a) (hb : GoalValid m z base b)
    (hm : base=true→a.plain ∧ b.plain) : GoalValid m z base (.arr a b) := by
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨ha.1,hb.1⟩,Nat.max_le.mpr ⟨ha.2.1,hb.2.1⟩,?_⟩
  cases base with
  | false=>rfl
  | true=>obtain ⟨h1,h2⟩:=hm rfl; simp [Form.plain,Form.flat,h1,h2]

theorem GoalValid.arrLeft {m z : Nat} {base : Bool} {a b : Form}
    (h : GoalValid m z base (.arr a b)) : GoalValid m z base a := by
  refine ⟨((Bool.and_eq_true _ _).mp h.1).1,Nat.le_trans (Nat.le_max_left ..) h.2.1,?_⟩
  cases base with
  | false=>rfl
  | true=>
    have h' : a.plain ∧ b.plain := by simpa [Form.plain,Form.flat] using h.2.2
    simp [h'.1]

theorem GoalValid.arrRight {m z : Nat} {base : Bool} {a b : Form}
    (h : GoalValid m z base (.arr a b)) : GoalValid m z base b := by
  refine ⟨((Bool.and_eq_true _ _).mp h.1).2,Nat.le_trans (Nat.le_max_right ..) h.2.1,?_⟩
  cases base with
  | false=>rfl
  | true=>
    have h' : a.plain ∧ b.plain := by simpa [Form.plain,Form.flat] using h.2.2
    simp [h'.2]

theorem GoalValid.arrPlain {m z : Nat} {a b : Form} (h : GoalValid m z true (.arr a b)) :
    a.plain ∧ b.plain := by simpa [Form.plain,Form.flat] using h.2.2

theorem GoalValid.ordinary {m z : Nat} {a : Form} (h : GoalValid m z false a) :
    GoalValid m z false (.arr a a) := h.arr h (by simp)

theorem GoalValid.plain {m z : Nat} {base : Bool} {a : Form}
    (h : GoalValid m z base a) (ha : a.plain) : GoalValid m z base (.arr a a) :=
  h.arr h (fun _=>⟨ha,ha⟩)

theorem GoalValid.self {m z : Nat} {base : Bool} {a : Form}
    (h : GoalValid m z base a) (ha : base=true→a.plain) : GoalValid m z base (.arr a a) :=
  h.arr h (fun e=>⟨ha e,ha e⟩)

theorem Plan.CoreValid.localGoal {m : Nat} {q : Plan} (h : q.CoreValid m) :
    GoalValid m q.depth q.base q.goal := ⟨h.goalFits,h.goalLevel,h.goalMask⟩

theorem Plan.CoreValid.childLocal {m : Nat} {q : Plan} (h : q.CoreValid m) {a : Form}
    (ha : GoalValid m q.depth q.base a) : (q.child a).CoreValid m :=
  h.child ha.1 ha.2.1 ha.2.2

/-- Fuel is charged after the structural proof, exactly by syntax height. -/
def Admitted (m : Nat) (q : Plan) (t : FactorPlan) : Prop :=
  Nonempty (TypedFactor m (q.withFuel t.height) t)

theorem Admitted.pick {m : Nat} {q : Plan} {i : Nat}
    (h : q.CoreValid m) (hi : q.has i) : Admitted m q (.pick i) := ⟨.pick (h.withFuel _) hi⟩

theorem Admitted.bind {m : Nat} {q r : Plan} {t : FactorPlan} (h : q.CoreValid m)
    (hm : (!q.base || !q.goal.flat)=true) (he : q.childBind=some r)
    (e : Admitted m r t) : Admitted m q (.bind t) := by
  obtain ⟨e⟩:=e
  refine ⟨.bind (h.withFuel _) hm (by simp [FactorPlan.height,Plan.withFuel])
    (Plan.bindWithFuel he _) ?_⟩
  simpa [FactorPlan.height] using e

theorem Admitted.feed {m : Nat} {q : Plan} {a : Form} {t u : FactorPlan} (h : q.CoreValid m)
    (hm : (!q.base || !q.goal.flat)=true) (ha : a.fits q.depth)
    (e : Admitted m (q.child (.arr a q.goal)) t) (f : Admitted m (q.child a) u) :
    Admitted m q (.feed a t u) := by
  obtain ⟨e⟩:=e; obtain ⟨f⟩:=f
  refine ⟨.feed (h.withFuel _) hm (by simp [FactorPlan.height,Plan.withFuel]) ha ?_ ?_⟩
  · exact e.refuel _ (by simp [FactorPlan.height,Plan.withFuel]; exact Nat.le_max_left ..)
  · exact f.refuel _ (by simp [FactorPlan.height,Plan.withFuel]; exact Nat.le_max_right ..)

theorem Admitted.seal {m : Nat} {q : Plan} {f a b : Form} {t : FactorPlan} (h : q.CoreValid m)
    (hm : (!q.base || !q.goal.flat)=true) (hf : f.fits q.depth) (ha : a.fits q.depth)
    (hl : a.level≤m) (hb : (!q.base || (f.flat && a.plain))=true)
    (he : q.goal=Form.plug a b) (eb : f.body=some b)
    (e : Admitted m (q.child f) t) : Admitted m q (.seal f a t) := by
  obtain ⟨e⟩:=e
  refine ⟨.seal (h.withFuel _) hm (by simp [FactorPlan.height,Plan.withFuel]) hf ha hl hb he eb ?_⟩
  rw [Plan.childWithFuel]
  simpa [FactorPlan.height] using e

theorem Admitted.replay {m : Nat} {q : Plan} {f b : Form} {t : FactorPlan} (h : q.CoreValid m)
    (hm : (!q.base || !q.goal.flat)=true) (hf : f.fits q.depth) (hz : 0<q.depth)
    (hb : (!q.base || f.flat)=true) (he : q.goal=b) (eb : f.body=some b)
    (e : Admitted m (q.child f) t) : Admitted m q (.replay f t) := by
  obtain ⟨e⟩:=e
  refine ⟨.replay (h.withFuel _) hm (by simp [FactorPlan.height,Plan.withFuel]) hf hz hb he eb ?_⟩
  rw [Plan.childWithFuel]
  simpa [FactorPlan.height] using e

#print axioms Admitted.bind
#print axioms Admitted.feed
#print axioms Admitted.seal
#print axioms Admitted.replay
end Aperture.Graded.Port
