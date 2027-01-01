import GradedClocks.ClosedOpening.StaticStrategy


namespace Aperture.Graded.Port
open Aperture.Graded Aperture.Graded.Raw
set_option autoImplicit false

/-- Each declared interface contributes its actual physical form height. -/
def Entry.heightCode : Entry → Nat
  | .val a=>a.heightCode
  | _=>0

def poolHeight : List Entry → Nat
  | []=>0
  | a::as=>max a.heightCode (poolHeight as)

theorem poolHeightLe {a : Entry} {as : List Entry} (ha : a∈as) :
    a.heightCode≤poolHeight as := by
  induction as with
  | nil=>contradiction
  | cons b bs ih=>
    cases List.mem_cons.mp ha with
    | inl h=>subst a; exact Nat.le_max_left ..
    | inr h=>exact Nat.le_trans (ih h) (Nat.le_max_right ..)

/-- A static local width accounting. It only reads the current plan,
not values or stack depth. -/
def Plan.width (q : Plan) : Nat :=
  max q.fuel (max q.depth (max q.pool.length (max q.goal.heightCode (poolHeight q.pool))))

/-- Width-free well-formedness of a declaration. Scope, level and
the stored-fold mask are actual local checks. -/
structure Plan.CoreValid (n : Nat) (q : Plan) : Prop where
  goalFits : q.goal.fits q.depth=true
  goalLevel : q.goal.level≤n
  goalMask : (!q.base || q.goal.plain || q.goal.flat)=true
  entry : ∀ e∈q.pool, match e with
    | .dead=>True
    | .port=>!q.base=true
    | .val a=>a.fits q.depth=true ∧ a.level≤n ∧ (!q.base || a.plain || a.flat)=true

theorem Plan.CoreValid.validAt {n d : Nat} {q : Plan} (h : q.CoreValid n) (hd : q.width≤d) :
    q.valid n d=true := by
  have hf : q.fuel≤d := Nat.le_trans (Nat.le_max_left ..) hd
  have hz : q.depth≤d := Nat.le_trans (Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)) hd
  have hl : q.pool.length≤d := by
    unfold width at hd
    omega
  have hg : q.goal.heightCode≤d := by
    unfold width at hd
    omega
  have hp : poolHeight q.pool≤d := by
    unfold width at hd
    omega
  unfold valid
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  refine ⟨⟨⟨⟨⟨hf, hz⟩, ?_⟩,?_⟩,h.goalMask⟩,?_⟩
  · omega
  · exact Form.checked.mpr ⟨h.goalFits,h.goalLevel,hg⟩
  · intro e he
    cases e with
    | dead=>rfl
    | port=>exact h.entry _ he
    | val a=>
      obtain ⟨ha,hb,hc⟩ := h.entry _ he
      have hheight : a.heightCode≤d := Nat.le_trans (poolHeightLe he) hp
      exact (Bool.and_eq_true _ _).mpr ⟨Form.checked.mpr ⟨ha,hb,hheight⟩,hc⟩

/-- A finite factor derivation with width-free local typing. Its fuel,
scope, pool alignment and interfaces are static declarations. -/
inductive TypedFactor (n : Nat) : Plan → FactorPlan → Type
  | pick {q : Plan} {i : Nat} :
      q.CoreValid n → q.has i=true → TypedFactor n q (.pick i)
  | bind {q r : Plan} {p : FactorPlan} :
      q.CoreValid n → (!q.base || !q.goal.flat)=true → 0<q.fuel →
      q.childBind=some r → TypedFactor n r p → TypedFactor n q (.bind p)
  | feed {q : Plan} {a : Form} {p v : FactorPlan} :
      q.CoreValid n → (!q.base || !q.goal.flat)=true → 0<q.fuel →
      a.fits q.depth=true →
      TypedFactor n (q.child (.arr a q.goal)) p →
      TypedFactor n (q.child a) v → TypedFactor n q (.feed a p v)
  | seal {q : Plan} {f a b : Form} {p : FactorPlan} :
      q.CoreValid n → (!q.base || !q.goal.flat)=true → 0<q.fuel →
      f.fits q.depth=true → a.fits q.depth=true → a.level≤n →
      (!q.base || (f.flat && a.plain))=true →
      q.goal=Form.plug a b → f.body=some b →
      TypedFactor n (q.child f) p → TypedFactor n q (.seal f a p)
  | replay {q : Plan} {f b : Form} {p : FactorPlan} :
      q.CoreValid n → (!q.base || !q.goal.flat)=true → 0<q.fuel →
      f.fits q.depth=true → 0<q.depth → (!q.base || f.flat)=true →
      q.goal=b → f.body=some b →
      TypedFactor n (q.child f) p → TypedFactor n q (.replay f p)

variable {n d : Nat} {q : Plan} {t : FactorPlan}

def TypedFactor.width : {q : Plan} → {t : FactorPlan} → TypedFactor n q t→Nat
  | q, _, .pick _ _=>q.width
  | q, _, .bind _ _ _ _ h=>max q.width h.width
  | q, _, .feed (a:=a) _ _ _ _ h k=>max q.width (max a.heightCode (max h.width k.width))
  | q, _, .seal (f:=f) (a:=a) (b:=b) _ _ _ _ _ _ _ _ _ h=>
    max q.width (max f.heightCode (max a.heightCode (max b.heightCode h.width)))
  | q, _, .replay (f:=f) _ _ _ _ _ _ _ _ h=>max q.width (max f.heightCode h.width)

theorem TypedFactor.localWidth (h : TypedFactor n q t) : q.width≤h.width := by
  cases h <;> simp [width] <;> exact Nat.le_max_left ..

theorem TypedFactor.coreValid (h : TypedFactor n q t) : q.CoreValid n := by
  cases h <;> assumption

theorem TypedFactor.checkedAt (h : TypedFactor n q t) (hd : h.width≤d) :
    FactorPlan.Valid n d q t := by
  induction h with
  | pick hq hi =>
    exact .pick (Plan.buildPick (hq.validAt hd) hi)
  | bind hq hb hf hc p ih =>
    simp only [width,Nat.max_le] at hd
    exact .bind (Plan.buildBind (hq.validAt hd.1) hb hf hc
      (p.coreValid.validAt (Nat.le_trans p.localWidth hd.2))) (ih hd.2)
  | @feed q a p v hq hb hf ha hp hv ip iv =>
    simp only [width,Nat.max_le] at hd
    have hz : q.depth≤d+1 := by have := hd.1; unfold Plan.width at this; omega
    exact .feed (Plan.buildFeed a (hq.validAt hd.1) hb hf ha hz hd.2.1
      (hp.coreValid.validAt (Nat.le_trans hp.localWidth hd.2.2.1))
      (hv.coreValid.validAt (Nat.le_trans hv.localWidth hd.2.2.2)))
      (ip hd.2.2.1) (iv hd.2.2.2)
  | @«seal» q f a b p hq hb hf hsf hsa hla hm he hfb hp ih =>
    simp only [width,Nat.max_le] at hd
    have hz : q.depth≤d+1 := by have := hd.1; unfold Plan.width at this; omega
    have hcan : q.canSeal n d f a b=true := by
      unfold Plan.canSeal
      simp only [Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨⟨Form.checked.mpr ⟨hsa,hla,hd.2.2.1⟩,hm⟩,he⟩
    exact .seal (Plan.buildSeal f a b (hq.validAt hd.1) hb hf hz hsf hd.2.1
      hsa hd.2.2.1 hfb (hp.coreValid.validAt (Nat.le_trans hp.localWidth hd.2.2.2.2))
      hcan (Form.fitsWire hd.2.2.2.1)) (ih hd.2.2.2.2)
  | @replay q f b p hq hb hf hsf hz hm he hfb hp ih =>
    simp only [width,Nat.max_le] at hd
    have hz' : q.depth≤d+1 := by have := hd.1; unfold Plan.width at this; omega
    have hcan : q.canReplay f b=true := by
      simp [Plan.canReplay,hz,hm,he]
    exact .replay (Plan.buildReplay f b (hq.validAt hd.1) hb hf hz' hsf hd.2.1
      hfb (hp.coreValid.validAt (Nat.le_trans hp.localWidth hd.2.2)) hcan) (ih hd.2.2)

/-- The numerical width is chosen from finite syntax and fixed for every
later reentry. At every larger width the actual decoder emits a checked
static private strategy. -/
theorem TypedFactor.compilesAt (h : TypedFactor n q t) (hd : h.width≤d) :
    ∃ p, t.compile n d q=some p :=
  FactorPlan.compileComplete (h.checkedAt hd)

#print axioms TypedFactor.checkedAt
#print axioms TypedFactor.compilesAt
end Aperture.Graded.Port


namespace Aperture.Graded.Port
open Aperture.Graded Aperture.Graded.Raw
set_option autoImplicit false

def Plan.withFuel (q : Plan) (p : Nat) : Plan := {q with fuel:=p}

theorem Plan.CoreValid.withFuel {n : Nat} {q : Plan} (h : q.CoreValid n) (p : Nat) :
    (q.withFuel p).CoreValid n :=
  ⟨h.goalFits,h.goalLevel,h.goalMask,h.entry⟩

theorem Plan.childWithFuel (q : Plan) (p : Nat) (a : Form) :
    (q.withFuel p).child a = (q.child a).withFuel (p-1) := rfl

theorem Plan.bindWithFuel {q r : Plan} (h : q.childBind=some r) (p : Nat) :
    (q.withFuel p).childBind=some (r.withFuel (p-1)) := by
  unfold childBind at h ⊢
  split at h <;> cases h <;> simp_all [withFuel,Plan.lambda,Plan.child,Plan.enter,Plan.store]

variable {n : Nat} {q : Plan} {t : FactorPlan}

/-- Static fuel need not be guessed when giving the local typing proof.
Every larger allowance than the syntax height preserves that proof.
Each child consumes one unit, even if siblings have different heights. -/
noncomputable def TypedFactor.refuel (h : TypedFactor n q t) (p : Nat) (hp : t.height≤p) :
    TypedFactor n (q.withFuel p) t := by
  induction h generalizing p with
  | pick hq hi=>exact .pick (hq.withFuel p) hi
  | @bind q r t hq hb hf hc b ih =>
    have hh : t.height≤p-1 := by simp [FactorPlan.height] at hp; omega
    exact .bind (hq.withFuel p) hb (by change 0<p; simp [FactorPlan.height] at hp; omega)
      (Plan.bindWithFuel hc p) (ih (p-1) hh)
  | @feed q a t u hq hb hf ha h1 h2 ih1 ih2 =>
    have hh1 : t.height≤p-1 := by simp [FactorPlan.height] at hp; omega
    have hh2 : u.height≤p-1 := by simp [FactorPlan.height] at hp; omega
    exact .feed (hq.withFuel p) hb (by change 0<p; simp [FactorPlan.height] at hp; omega) ha
      (ih1 (p-1) hh1) (ih2 (p-1) hh2)
  | @«seal» q f a b t hq hb hf hsf hsa hla hmask he hfb h1 ih =>
    have hh : t.height≤p-1 := by simp [FactorPlan.height] at hp; omega
    exact .seal (hq.withFuel p) hb (by change 0<p; simp [FactorPlan.height] at hp; omega)
      hsf hsa hla hmask he hfb (ih (p-1) hh)
  | @replay q f b t hq hb hf hsf hz hm he hfb h1 ih =>
    have hh : t.height≤p-1 := by simp [FactorPlan.height] at hp; omega
    exact .replay (hq.withFuel p) hb (by change 0<p; simp [FactorPlan.height] at hp; omega)
      hsf hz hm he hfb (ih (p-1) hh)

noncomputable def TypedFactor.initialAtHeight {p : Nat} (h : TypedFactor n (Plan.initial p) t) :
    TypedFactor n (Plan.initial t.height) t := h.refuel t.height (Nat.le_refl _)

theorem TypedFactor.launchAtWidth {p d : Nat} (h : TypedFactor n (Plan.initial p) t)
    (hd : h.initialAtHeight.width≤d) : ∃ s, t.launch n d=some s :=
  h.initialAtHeight.compilesAt hd

#print axioms TypedFactor.refuel
#print axioms TypedFactor.launchAtWidth
end Aperture.Graded.Port


namespace Aperture.Graded.Port
open Aperture.Graded Aperture.Graded.Raw
set_option autoImplicit false

theorem Plan.validCore {q : Plan} {n d : Nat} (h : q.valid n d=true) :
    q.CoreValid n := by
  simp only [Plan.valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨_,_⟩,_⟩,hg⟩,hm⟩,he⟩ := h
  obtain ⟨hf,hl,_⟩ := Form.checked.mp hg
  refine ⟨hf,hl,hm,?_⟩
  intro e hin
  have hv := he e hin
  cases e with
  | dead=>trivial
  | port=>exact hv
  | val a=>
    obtain ⟨ha,hmask⟩ := (Bool.and_eq_true _ _).mp hv
    obtain ⟨haf,hal,_⟩ := Form.checked.mp ha
    exact ⟨haf,hal,hmask⟩

/-- The actual local Boolean check at the width of just the declared
plan is an exact decision procedure for width-free core validity. -/
theorem Plan.coreIff {q : Plan} {n : Nat} :
    q.CoreValid n ↔ q.valid n q.width=true :=
  ⟨fun h=>h.validAt (Nat.le_refl _),Plan.validCore⟩

/-- Decidable local typing checker for the finite factor syntax.
It computes an actual width-free typed derivation rather than
merely a success bit. -/
def proofOption (p : Prop) [Decidable p] : Option (PLift p) :=
  if h : p then some ⟨h⟩ else none

@[simp] theorem proofOptionTrue {p : Prop} [Decidable p] (h : p) :
    proofOption p=some ⟨h⟩ := by simp [proofOption,h]

def FactorPlan.check (n : Nat) (q : Plan) :
    (t : FactorPlan) → Option (TypedFactor n q t)
  | .pick i => do
    let hq ← proofOption (q.valid n q.width=true)
    if hi : q.has i=true then some (.pick (Plan.validCore hq.down) hi) else none
  | .bind p => do
    let hq ← proofOption (q.valid n q.width=true)
    let hb ← proofOption ((!q.base || !q.goal.flat)=true)
    let hf ← proofOption (0<q.fuel)
    match hc : q.childBind with
    | some r=>(p.check n r).map (.bind (Plan.validCore hq.down) hb.down hf.down hc)
    | none=>none
  | .feed a p v=>do
    let hq ← proofOption (q.valid n q.width=true)
    let hb ← proofOption ((!q.base || !q.goal.flat)=true)
    let hf ← proofOption (0<q.fuel)
    let ha ← proofOption (a.fits q.depth=true)
    let u ← p.check n (q.child (.arr a q.goal))
    let w ← v.check n (q.child a)
    some (.feed (Plan.validCore hq.down) hb.down hf.down ha.down u w)
  | .seal f a p=>do
    let hq ← proofOption (q.valid n q.width=true)
    let hb ← proofOption ((!q.base || !q.goal.flat)=true)
    let hf ← proofOption (0<q.fuel)
    let hsf ← proofOption (f.fits q.depth=true)
    let hsa ← proofOption (a.fits q.depth=true)
    let hla ← proofOption (a.level≤n)
    let hm ← proofOption ((!q.base || (f.flat && a.plain))=true)
    match hfb : f.body with
    | none=>none
    | some b=>do
      let he ← proofOption (q.goal=Form.plug a b)
      let u ← p.check n (q.child f)
      some (.seal (Plan.validCore hq.down) hb.down hf.down hsf.down hsa.down hla.down hm.down he.down hfb u)
  | .replay f p=>do
    let hq ← proofOption (q.valid n q.width=true)
    let hb ← proofOption ((!q.base || !q.goal.flat)=true)
    let hf ← proofOption (0<q.fuel)
    let hsf ← proofOption (f.fits q.depth=true)
    let hz ← proofOption (0<q.depth)
    let hm ← proofOption ((!q.base || f.flat)=true)
    match hfb : f.body with
    | none=>none
    | some b=>do
      let he ← proofOption (q.goal=b)
      let u ← p.check n (q.child f)
      some (.replay (Plan.validCore hq.down) hb.down hf.down hsf.down hz.down hm.down he.down hfb u)

theorem FactorPlan.checkComplete {n : Nat} {q : Plan} {t : FactorPlan}
    (tk : TypedFactor n q t) : ∃ w, t.check n q=some w := by
  induction tk with
  | pick hq hi=>
    simp [FactorPlan.check,Plan.coreIff.mp hq,hi]
  | bind hq hb hf hc t ih=>
    obtain ⟨w,hw⟩ := ih
    simp only [FactorPlan.check,Plan.coreIff.mp hq,hb,hf,proofOptionTrue]
    split <;> simp_all
    all_goals subst_vars <;> simp_all
  | feed hq hb hf ha t u ih1 ih2=>
    obtain ⟨w,hw⟩ := ih1
    obtain ⟨v,hv⟩ := ih2
    simp [FactorPlan.check,Plan.coreIff.mp hq,hb,hf,ha,hw,hv]
  | «seal» hq hb hf hsf hsa hla hm he hfb t ih=>
    obtain ⟨w,hw⟩ := ih
    simp only [FactorPlan.check,Plan.coreIff.mp hq,hb,hf,hsf,hsa,hla,hm,proofOptionTrue]
    split <;> simp_all
    all_goals subst_vars <;> simp_all
  | replay hq hb hf hsf hz hm he hfb t ih=>
    obtain ⟨w,hw⟩ := ih
    simp only [FactorPlan.check,Plan.coreIff.mp hq,hb,hf,hsf,hz,hm,proofOptionTrue]
    split <;> simp_all
    all_goals subst_vars <;> simp_all

/-- Automatic finite width and digit-plan compiler on declared factor
syntax. Neither runtime data nor future numerical answers enter it. -/
def FactorPlan.autoLaunch (n : Nat) (t : FactorPlan) :
    Option (Sigma fun d=>Static n d (Plan.initial t.height)) := do
  let h ← t.check n (Plan.initial t.height)
  let p ← t.launch n h.width
  some ⟨h.width,p⟩

theorem FactorPlan.autoLaunchComplete {n p : Nat} {t : FactorPlan}
    (h : TypedFactor n (Plan.initial p) t) : ∃ root, t.autoLaunch n=some root := by
  obtain ⟨k,hk⟩ := FactorPlan.checkComplete h.initialAtHeight
  obtain ⟨v,hv⟩ := k.compilesAt (Nat.le_refl _)
  exact ⟨⟨k.width,v⟩,by simp [FactorPlan.autoLaunch,hk,FactorPlan.launch,hv]⟩

#print axioms FactorPlan.checkComplete
#print axioms FactorPlan.autoLaunchComplete
end Aperture.Graded.Port
