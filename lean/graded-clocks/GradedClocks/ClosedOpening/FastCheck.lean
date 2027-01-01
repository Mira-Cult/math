import GradedClocks.ClosedOpening.FastEmit

namespace Aperture.Graded.Port
open Aperture.Graded Aperture.Graded.Raw
set_option autoImplicit false

theorem Form.fitsMono {a : Form} {z z' : Nat} (h : a.fits z=true) (hz : z≤z') :
    a.fits z'=true := by
  induction a with
  | out=>rfl
  | slot i=>
    simp only [fits,decide_eq_true_eq] at h ⊢
    omega
  | arr a b ia ib=>
    simp only [fits,Bool.and_eq_true] at h ⊢
    exact ⟨ia h.1,ib h.2⟩
  | closed a ih=>exact h
  | fold a ih=>exact h

/-- Reusing the checked pool invariant is sound; no full pool scan is
needed for a child that changes only its goal and allowance. -/
theorem Plan.CoreValid.child {n : Nat} {q : Plan} {a : Form}
    (h : q.CoreValid n)
    (hf : a.fits q.depth=true) (hl : a.level≤n)
    (hm : (!q.base || a.plain || a.flat)=true) :
    (q.child a).CoreValid n := ⟨hf,hl,hm,h.entry⟩

theorem Plan.CoreValid.lambda {n : Nat} {q : Plan} {a b : Form}
    (h : q.CoreValid n) (he : q.goal=.arr a b) :
    (q.lambda a b).CoreValid n := by
  have hf := h.goalFits
  have hl := h.goalLevel
  have hm := h.goalMask
  rw [he] at hf hl hm
  simp only [Form.fits,Bool.and_eq_true] at hf
  simp only [Form.level,Nat.max_le] at hl
  have haMask : (!q.base || a.plain || a.flat)=true := by
    cases hb : q.base <;> simp_all [Form.plain,Form.flat]
  have hbMask : (!q.base || b.plain || b.flat)=true := by
    cases hb : q.base <;> simp_all [Form.plain,Form.flat]
  refine ⟨hf.2,hl.2,hbMask,?_⟩
  intro e he'
  cases List.mem_cons.mp he' with
  | inl hh => subst e; exact ⟨hf.1,hl.1,haMask⟩
  | inr hh => exact h.entry e hh

theorem Plan.CoreValid.enter {n : Nat} {q : Plan} {a : Form}
    (h : q.CoreValid n) (he : q.goal=.closed a) :
    (q.enter a).CoreValid n := by
  have hf := h.goalFits
  have hl := h.goalLevel
  rw [he] at hf hl
  have ha : a.fits 1=true := hf
  have haLevel : a.level≤n := by simp [Form.level] at hl; omega
  refine ⟨Form.fitsMono ha (Nat.succ_pos _),haLevel,rfl,?_⟩
  intro e he'
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp he'
  have hu' := h.entry u hu
  cases u with
  | dead=>trivial
  | port=>rfl
  | val b=>
    obtain ⟨hf',hl',_⟩ := hu'
    obtain ⟨hr,hlev,_⟩ := Form.allocated hf'
    exact ⟨hr,by rwa [hlev],rfl⟩

theorem Plan.CoreValid.store {n : Nat} {q : Plan} {a : Form}
    (h : q.CoreValid n) (he : q.goal=.fold a) :
    (q.store a).CoreValid n := by
  have hf := h.goalFits
  rw [he] at hf
  simp only [Form.fits,Bool.and_eq_true] at hf
  have haLevel := (Form.height hf.1).1
  rw [Form.simple hf.2] at haLevel
  refine ⟨Form.fitsMono hf.1 (Nat.succ_pos _),Nat.le_trans haLevel (Nat.zero_le n),?_,?_⟩
  · change (false || a.plain || a.flat)=true
    simp [hf.2]
  · intro e he'
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp he'
    have h' := h.entry u hu
    cases u with
    | dead | port=>trivial
    | val b =>
      cases b with
      | out | slot | arr | closed=>trivial
      | fold c=>
        obtain ⟨hf,hl,_⟩ := h'
        exact ⟨hf,hl,rfl⟩

theorem Plan.CoreValid.bindChild {n : Nat} {q r : Plan}
    (h : q.CoreValid n) (he : q.childBind=some r) : r.CoreValid n := by
  unfold Plan.childBind at he
  split at he
  · rename_i _ a b hgoal
    cases he
    exact h.lambda hgoal
  · rename_i _ a hgoal
    cases he
    exact h.enter hgoal
  · rename_i _ a hgoal
    cases he
    exact h.store hgoal
  · contradiction

theorem Plan.CoreValid.feedChild {n : Nat} {q : Plan} {a : Form}
    (h : q.CoreValid n)
    (hb : (!q.base || !q.goal.flat)=true)
    (ha : a.fits q.depth=true) (hl : a.level≤n)
    (hm : (!q.base || a.plain)=true) :
    (q.child (.arr a q.goal)).CoreValid n ∧ (q.child a).CoreValid n := by
  have hma : (!q.base || a.plain || a.flat)=true := by
    cases h : q.base <;> simp_all
  have hmg : (!q.base || q.goal.plain)=true := by
    cases hbase : q.base <;> simp_all
    have := h.goalMask
    simp_all
  have hmb : (!q.base || (Form.arr a q.goal).plain || (Form.arr a q.goal).flat)=true := by
    cases hbase : q.base <;> simp_all [Form.plain,Form.flat]
  have hab : (Form.arr a q.goal).fits q.depth=true := (Bool.and_eq_true _ _).mpr ⟨ha,h.goalFits⟩
  exact ⟨h.child hab (Nat.max_le.mpr ⟨hl,h.goalLevel⟩) hmb,h.child ha hl hma⟩

theorem Plan.CoreValid.binderChild {n : Nat} {q : Plan} {f : Form}
    (h : q.CoreValid n)
    (hf : f.fits q.depth=true) (hl : f.level≤n)
    (hm : (!q.base || f.flat)=true) : (q.child f).CoreValid n := by
  apply h.child hf hl
  cases hb : q.base <;> simp_all

/-- Width-free factor checker carrying the already checked entire
pool invariant through each recursive call. Only newly introduced
forms, the local goal and Pick/Seal/Replay conditions are inspected. -/
def FactorPlan.checkFast (n : Nat) :
    (q : Plan) → (t : FactorPlan) → q.CoreValid n → Option (TypedFactor n q t)
  | q,.pick i,hq=>if hi : q.has i=true then some (.pick hq hi) else none
  | q,.bind p,hq=>do
    let hb ← proofOption ((!q.base || !q.goal.flat)=true)
    let hf ← proofOption (0<q.fuel)
    match hc : q.childBind with
    | none=>none
    | some r=>(p.checkFast n r (hq.bindChild hc)).map (.bind hq hb.down hf.down hc)
  | q,.feed a p v,hq=>do
    let hb ← proofOption ((!q.base || !q.goal.flat)=true)
    let hf ← proofOption (0<q.fuel)
    let ha ← proofOption (a.fits q.depth=true)
    let hl ← proofOption (a.level≤n)
    let hm ← proofOption ((!q.base || a.plain)=true)
    let hp := hq.feedChild hb.down ha.down hl.down hm.down
    let u ← p.checkFast n (q.child (.arr a q.goal)) hp.1
    let w ← v.checkFast n (q.child a) hp.2
    some (.feed hq hb.down hf.down ha.down u w)
  | q,.seal f a p,hq=>do
    let hb ← proofOption ((!q.base || !q.goal.flat)=true)
    let hf ← proofOption (0<q.fuel)
    let hsf ← proofOption (f.fits q.depth=true)
    let hlf ← proofOption (f.level≤n)
    let hmf ← proofOption ((!q.base || f.flat)=true)
    let hsa ← proofOption (a.fits q.depth=true)
    let hla ← proofOption (a.level≤n)
    let hm ← proofOption ((!q.base || (f.flat && a.plain))=true)
    match hfb : f.body with
    | none=>none
    | some b=>do
      let he ← proofOption (q.goal=Form.plug a b)
      let u ← p.checkFast n (q.child f) (hq.binderChild hsf.down hlf.down hmf.down)
      some (.seal hq hb.down hf.down hsf.down hsa.down hla.down hm.down he.down hfb u)
  | q,.replay f p,hq=>do
    let hb ← proofOption ((!q.base || !q.goal.flat)=true)
    let hf ← proofOption (0<q.fuel)
    let hsf ← proofOption (f.fits q.depth=true)
    let hlf ← proofOption (f.level≤n)
    let hz ← proofOption (0<q.depth)
    let hm ← proofOption ((!q.base || f.flat)=true)
    match hfb : f.body with
    | none=>none
    | some b=>do
      let he ← proofOption (q.goal=b)
      let u ← p.checkFast n (q.child f) (hq.binderChild hsf.down hlf.down hm.down)
      some (.replay hq hb.down hf.down hsf.down hz.down hm.down he.down hfb u)

theorem initialCore (n p : Nat) : (Plan.initial p).CoreValid n := by
  refine ⟨rfl,Nat.zero_le _,rfl,?_⟩
  intro e he
  have hh : e=Entry.port := List.mem_singleton.mp he
  subst e
  rfl

def FactorPlan.checkRootFast (n : Nat) (t : FactorPlan) :
    Option (TypedFactor n (Plan.initial t.height) t) :=
  t.checkFast n (Plan.initial t.height) (initialCore n t.height)


theorem FactorPlan.checkFastComplete {n : Nat} {q : Plan} {t : FactorPlan}
    (tk : TypedFactor n q t) : ∀ hq, ∃ w, t.checkFast n q hq=some w := by
  induction tk with
  | pick hq hi=>
    intro kq
    exact ⟨.pick kq hi,by simp [FactorPlan.checkFast,hi]⟩
  | bind hq hb hf hc t ih=>
    intro kq
    obtain ⟨w,hw⟩ := ih t.coreValid
    simp only [FactorPlan.checkFast,hb,hf,proofOptionTrue]
    split <;> simp_all
    all_goals subst_vars <;> simp_all
  | @feed q a p v hq hb hf ha t u ih1 ih2=>
    intro kq
    have hl : a.level≤n := u.coreValid.goalLevel
    have hm : (!q.base || a.plain)=true := by
      have hh := t.coreValid.goalMask
      change (!q.base || (Form.arr a q.goal).plain || (Form.arr a q.goal).flat)=true at hh
      cases hb : q.base <;> simp_all [Form.plain,Form.flat]
    obtain ⟨w,hw⟩ := ih1 t.coreValid
    obtain ⟨v,hv⟩ := ih2 u.coreValid
    simp [FactorPlan.checkFast,hb,hf,ha,hl,hm,hw,hv]
  | @«seal» q f a b p hq hb hf hsf hsa hla hm he hfb t ih=>
    intro kq
    have hlf : f.level≤n := t.coreValid.goalLevel
    have hmf : (!q.base || f.flat)=true := by
      cases hbase : q.base <;> simp_all
    obtain ⟨w,hw⟩ := ih t.coreValid
    simp only [FactorPlan.checkFast,hb,hf,hsf,hlf,hmf,hsa,hla,hm,proofOptionTrue]
    split <;> simp_all
    all_goals subst_vars <;> simp_all
  | @replay q f b p hq hb hf hsf hz hm he hfb t ih=>
    intro kq
    have hlf : f.level≤n := t.coreValid.goalLevel
    obtain ⟨w,hw⟩ := ih t.coreValid
    simp only [FactorPlan.checkFast,hb,hf,hsf,hlf,hz,hm,proofOptionTrue]
    split <;> simp_all
    all_goals subst_vars <;> simp_all

theorem FactorPlan.checkRootFastComplete {n p : Nat} {t : FactorPlan}
    (h : TypedFactor n (Plan.initial p) t) :
    ∃ w,t.checkRootFast n=some w :=
  FactorPlan.checkFastComplete h.initialAtHeight (initialCore _ _)

#print axioms FactorPlan.checkFastComplete
#print axioms FactorPlan.checkRootFastComplete

end Aperture.Graded.Port
