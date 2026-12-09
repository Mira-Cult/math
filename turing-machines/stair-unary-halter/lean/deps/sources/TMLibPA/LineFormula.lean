import TMLibPA.Trace3

/-! Exact actual-arm lowering to positive arithmetic. Unknown numeric tags
are totalized as in RadixLine; all authorized row codes and clocks are exact. -/
namespace TMLibPA.LineFormula

open BeeperPA BeeperPA.Spec.PA BeeperPA.PATrace BeeperPA.PAControls
open TMLib.Generic TMLib.Generic.Geometry
open TMLibPA.RadixLine TMLibPA.Trace3
set_option autoImplicit false
set_option maxHeartbeats 1000000

private def choose {A : Type} (xs : List A) (f : A → PosForm) : PosForm :=
  posDisjList (xs.map f)

private theorem choose_exact {A : Type} (e : Env) (xs : List A) (f : A → PosForm) :
    (choose xs f).toForm.holds e ↔ ∃ a ∈ xs, (f a).toForm.holds e := by
  rw [choose,posDisjList_toForm,disjList_holds]
  simp only [List.map_map,List.mem_map,Function.comp_apply]
  constructor
  · rintro ⟨_,⟨a,h,rfl⟩,he⟩
    exact ⟨a,h,he⟩
  · rintro ⟨a,h,he⟩
    exact ⟨_,⟨a,h,rfl⟩,he⟩

private theorem choose_scope {A : Type} (xs : List A) (f : A → PosForm)
    (h : ∀ a ∈ xs, (f a).WellScoped) : (choose xs f).WellScoped := by
  apply posDisjList_wellScoped
  rintro _ hmem
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hmem
  exact h a ha

private theorem choose_free {A : Type} (xs : List A) (f : A → PosForm) {v : Nat}
    (h : v ∈ (choose xs f).toForm.freeVars) :
    ∃ a ∈ xs, v ∈ (f a).toForm.freeVars := by
  rw [choose,posDisjList_toForm,List.map_map] at h
  obtain ⟨_,hf,hv⟩ := freeVars_disjList_subset h
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hf
  exact ⟨a,ha,hv⟩

private def pushTerm (base : Nat) (d rest : Term) : Term := .add d (.mul (.num base) rest)

private def splitByBase (base x u d : Nat) (P : PosForm) : PosForm :=
  .bEx u (.succ (.var x)) (.bEx d (.num base) (.and
    (.eq (.var x) (pushTerm base (.var d) (.var u))) P))

private theorem split_exact (e : Env) (base x u d : Nat) (P : PosForm)
    (hb : 0 < base) (hx : x ≠ u) (hy : x ≠ d) (hd : u ≠ d) :
    (splitByBase base x u d P).toForm.holds e ↔
      P.toForm.holds ((e.update u (e x / base)).update d (e x % base)) := by
  simp only [splitByBase,PosForm.toForm]
  rw [bEx_holds _ _ _ _ (by simpa [Term.vars] using Ne.symm hx)]
  simp only [bEx_holds _ _ _ _ (by simp [vars_num] : d ∉ (Term.num base).vars),and_holds]
  have fact1 (a b : Nat) : (Form.eq (.var x) (pushTerm base (.var d) (.var u))).holds
      ((e.update u a).update d b) ↔ e x = b + base*a := by
    simp [Form.holds,pushTerm,Term.eval,eval_num,Env.update,hx,hy,hd]
  constructor
  · rintro ⟨a,_,b,hb',h, hp⟩
    simp only [eval_num] at hb'
    rw [fact1] at h
    have eqD : e x % base = b := by rw [h,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hb']
    have eqU : e x / base = a := by
      rw [h,Nat.add_mul_div_left _ _ hb,Nat.div_eq_of_lt hb',Nat.zero_add]
    rwa [eqD,eqU]
  · intro h
    refine ⟨e x/base,?_,e x%base,?_,?_,h⟩
    · have := Nat.div_le_self (e x) base
      simp [Term.eval]
      omega
    · rw [eval_num]
      exact Nat.mod_lt _ hb
    · rw [fact1]
      exact (Nat.mod_add_div _ _).symm

private theorem split_free {base x u d : Nat} {P : PosForm} {v : Nat}
    (h : v ∈ (splitByBase base x u d P).toForm.freeVars) :
    v = x ∨ (v ≠ u ∧ v ≠ d ∧ v ∈ P.toForm.freeVars) := by
  obtain ⟨hu,hh⟩ := freeVars_bEx_subset h
  rcases hh with hm | h2
  · exact .inl (by simpa [Term.vars] using hm)
  obtain ⟨hd,hh⟩ := freeVars_bEx_subset h2
  rcases hh with hm | hh
  · simp [vars_num] at hm
  rcases free_and.mp hh with hm | hm
  · simp [PosForm.toForm,Form.freeVars,pushTerm,Term.vars,vars_num,hu,hd] at hm
    exact .inl hm
  · exact .inr ⟨hu,hd,hm⟩

private def q0 : Term := .var 12
private def l0 : Term := .var 13
private def r0 : Term := .var 14
private def q1 : Term := .var 16
private def l1 : Term := .var 17
private def r1 : Term := .var 18
private def uL : Term := .var 20
private def dL : Term := .var 21
private def uR : Term := .var 22
private def dR : Term := .var 23

private def assign (s l r : Term) : PosForm :=
  .and (.eq q1 s) (.and (.eq l1 l) (.eq r1 r))

private theorem assign_exact (e : Env) (s l r : Term) :
    (assign s l r).toForm.holds e ↔ Trace3.read e post = ⟨s.eval e,l.eval e,r.eval e⟩ := by
  simp [assign,PosForm.toForm,and_holds,Form.holds,Trace3.read,post,q1,l1,r1,Term.eval]

private def inactive (n : Nat) : PosForm := .or (.eq q0 .zero) (.lt (.num n) q0)

private theorem readState_none {n s : Nat} : @readState n s = none ↔ s = 0 ∨ n < s := by
  by_cases h0 : s = 0
  · simp [readState,h0]
  · by_cases h : s - 1 < n
    · simp [readState,h0,h]
      omega
    · simp [readState,h0,h]
      omega

private theorem readState_some {n s : Nat} (q : Fin n) :
    readState s = some q ↔ s = q.val+1 := by
  constructor
  · intro h
    have h0 : s ≠ 0 := by intro e; simp [readState,e] at h
    by_cases hh : s-1<n
    · simp [readState,h0,hh] at h
      have he := congrArg Fin.val h
      simp at he
      omega
    · simp [readState,h0,hh] at h
  · intro h
    subst s
    exact readState_code (some q)

private theorem inactive_exact (n : Nat) (e : Env) :
    (inactive n).toForm.holds e ↔ @readState n (e 12) = none := by
  rw [readState_none]
  simp [inactive,PosForm.toForm,or_holds,Form.holds,q0,Term.eval,eval_num]

private def guarded {n k : Nat} (M : Machine n k Int LR)
    (f : Option (Arm n k LR) → PosForm) : PosForm :=
  choose (List.finRange n) fun q =>
    .and (.eq q0 (.num (q.val+1)))
      (choose (List.finRange (k+1)) fun d =>
        .and (.eq dR (.num d.val)) (f ((readInk M.blank d.val).bind (M.transition q))))

private theorem guarded_exact {n k : Nat} (M : Machine n k Int LR)
    (f : Option (Arm n k LR) → PosForm) (e : Env) (d : Fin (k+1))
    (hd : e 23 = d.val) :
    (guarded M f).toForm.holds e ↔
      ∃ q : Fin n, readState (e 12) = some q ∧
        (f ((readInk M.blank d.val).bind (M.transition q))).toForm.holds e := by
  simp only [guarded,choose_exact,List.mem_finRange,true_and,PosForm.toForm,and_holds,
      Form.holds,q0,dR,Term.eval,eval_num,hd]
  constructor
  · rintro ⟨q,hq,a,ha,harm⟩
    have ed : d = a := Fin.ext ha
    subst a
    exact ⟨q,(readState_some q).mpr hq,harm⟩
  · rintro ⟨q,hq,harm⟩
    exact ⟨q,(readState_some q).mp hq,d,rfl,harm⟩

private def effect {n k : Nat} (M : Machine n k Int LR) :
    Option (Arm n k LR) → PosForm
  | none => assign .zero l0 r0
  | some a =>
    let w := Term.num (inkCode M.blank a.write)
    let s := Term.num (stateCode a.next)
    match a.move with
    | .right => assign s (pushTerm (k+1) w l0) uR
    | .left => assign s uL (pushTerm (k+1) dL (pushTerm (k+1) w uR))

private def observe {n k : Nat} : Option (Arm n k LR) → PosForm
  | none => .bot
  | some a => if a.marked then .top else .bot

def stepPos {n k : Nat} (M : Machine n k Int LR) : PosForm :=
  splitByBase (k+1) 13 20 21 (splitByBase (k+1) 14 22 23
    (.or (.and (inactive n) (assign q0 l0 r0)) (guarded M (effect M))))

def eventPos {n k : Nat} (M : Machine n k Int LR) : PosForm :=
  splitByBase (k+1) 14 22 23 (guarded M observe)

theorem step_exact {n k : Nat} (M : Machine n k Int LR) (e : Env) :
    (stepPos M).toForm.holds e ↔ Trace3.read e post = (fire M (Trace3.read e pre)).1 := by
  rw [stepPos,split_exact _ _ _ _ _ _ (by omega) (by decide) (by decide) (by decide),
      split_exact _ _ _ _ _ _ (by omega) (by decide) (by decide) (by decide)]
  let b := k+1
  let g := (((e.update 20 (e 13/b)).update 21 (e 13%b)).update 22 (e 14/b)).update 23 (e 14%b)
  let dr : Fin b := ⟨e 14%b, Nat.mod_lt _ (by omega)⟩
  have dg : g 23 = dr.val := by simp [g,dr,Env.update]
  change (PosForm.or _ _).toForm.holds g ↔ _
  rw [PosForm.toForm,or_holds,PosForm.toForm,and_holds,inactive_exact,assign_exact,guarded_exact M _ g dr dg]
  have gs : g 12 = e 12 := by simp [g,Env.update]
  rw [gs]
  cases hs : @readState n (e 12) with
  | none =>
    simp [fire,Trace3.read,pre,hs,post,Term.eval,q0,l0,r0,g,Env.update]
  | some q =>
    simp only [fire,Trace3.read,pre,hs,reduceCtorEq,false_and,false_or,Option.some.injEq,exists_eq_left']
    rw [show dr.val = e 14 % (k+1) from rfl]
    cases (readInk M.blank (e 14%(k+1))).bind (M.transition q) with
    | none =>
      simp [effect,assign_exact,Trace3.read,post,Term.eval,l0,r0,g,Env.update]
    | some a =>
      cases hm : a.move <;>
        simp [effect,hm,assign_exact,Trace3.read,post,Term.eval,eval_num,l0,uL,dL,uR,
          pushTerm,push,g,Env.update,b]

theorem event_exact {n k : Nat} (M : Machine n k Int LR) (e : Env) :
    (eventPos M).toForm.holds e ↔ (fire M (Trace3.read e pre)).2.beep = true := by
  rw [eventPos,split_exact _ _ _ _ _ _ (by omega) (by decide) (by decide) (by decide)]
  let g := (e.update 22 (e 14/(k+1))).update 23 (e 14%(k+1))
  let dr : Fin (k+1) := ⟨e 14%(k+1), Nat.mod_lt _ (by omega)⟩
  rw [guarded_exact M _ g dr (by simp [g,dr,Env.update])]
  have gs : g 12 = e 12 := by simp [g,Env.update]
  rw [gs]
  cases hs : @readState n (e 12) with
  | none => simp [fire,Trace3.read,pre,hs,Tick.beep]
  | some q =>
    simp only [fire,Trace3.read,pre,hs,Option.some.injEq,exists_eq_left']
    change (observe ((readInk M.blank dr.val).bind (M.transition q))).toForm.holds g ↔ _
    rw [show dr.val = e 14 % (k+1) from rfl]
    cases (readInk M.blank (e 14%(k+1))).bind (M.transition q) with
    | none => simp [observe,PosForm.toForm,bot_holds,Tick.beep]
    | some a => cases h : a.marked <;> simp [observe,h,PosForm.toForm,bot_holds,top_holds,Tick.beep]


private theorem split_scope {b x u d : Nat} {P : PosForm} (h : x ≠ u) (hp : P.WellScoped) :
    (splitByBase b x u d P).WellScoped := by
  simp [splitByBase,PosForm.WellScoped,Term.vars,Ne.symm h,vars_num,hp]

private theorem guard_scope {n k : Nat} (M : Machine n k Int LR)
    (f : Option (Arm n k LR) → PosForm) (h : ∀ a, (f a).WellScoped) :
    (guarded M f).WellScoped := by
  apply choose_scope
  intro q _
  refine ⟨trivial,?_⟩
  apply choose_scope
  intro d _
  exact ⟨trivial,h _⟩

private theorem assign_scope (s l r : Term) : (assign s l r).WellScoped :=
  ⟨trivial,trivial,trivial⟩

private theorem effect_scope {n k : Nat} (M : Machine n k Int LR) (a : Option (Arm n k LR)) :
    (effect M a).WellScoped := by
  cases a with
  | none => exact assign_scope _ _ _
  | some a => cases m : a.move <;> simp [effect,m,assign_scope]

private theorem observe_scope {n k : Nat} (a : Option (Arm n k LR)) : (observe a).WellScoped := by
  cases a with
  | none => trivial
  | some a => cases h : a.marked <;> simp [observe,h,PosForm.WellScoped]

theorem step_scope {n k : Nat} (M : Machine n k Int LR) : (stepPos M).WellScoped :=
  split_scope (by decide) (split_scope (by decide)
    ⟨⟨⟨trivial,trivial⟩, assign_scope _ _ _⟩,guard_scope M _ (effect_scope M)⟩)

theorem event_scope {n k : Nat} (M : Machine n k Int LR) : (eventPos M).WellScoped :=
  split_scope (by decide) (guard_scope M _ observe_scope)

private theorem guard_free {n k v : Nat} {M : Machine n k Int LR}
    {f : Option (Arm n k LR) → PosForm} (h : v ∈ (guarded M f).toForm.freeVars) :
    v = 12 ∨ v = 23 ∨ ∃ a, v ∈ (f a).toForm.freeVars := by
  obtain ⟨_,_,hx⟩ := choose_free _ _ h
  rcases free_and.mp hx with hq | h'
  · exact .inl (by simpa [PosForm.toForm,Form.freeVars,q0,Term.vars,vars_num] using hq)
  obtain ⟨_,_,hx⟩ := choose_free _ _ h'
  rcases free_and.mp hx with hq | h'
  · exact .inr (.inl (by simpa [PosForm.toForm,Form.freeVars,dR,Term.vars,vars_num] using hq))
  · exact .inr (.inr ⟨_,h'⟩)

private def work (v : Nat) : Prop :=
  (preVar v ∨ postVar v) ∨ v = 20 ∨ v = 21 ∨ v = 22 ∨ v = 23

private theorem effect_free {n k v : Nat} {M : Machine n k Int LR} {a : Option (Arm n k LR)}
    (h : v ∈ (effect M a).toForm.freeVars) : work v := by
  cases a with
  | none =>
    simp [effect,assign,PosForm.toForm,Form.and,Form.freeVars,Term.vars,l0,r0,q1,l1,r1] at h
    simp only [work,preVar,postVar,pre,post]
    omega
  | some a =>
    cases hm : a.move <;>
      simp [effect,hm,assign,PosForm.toForm,Form.and,Form.freeVars,Term.vars,
        q1,l1,r1,l0,dL,uL,uR,pushTerm,vars_num] at h <;>
      simp only [work,preVar,postVar,pre,post] <;> omega

private theorem observe_free {n k v : Nat} {a : Option (Arm n k LR)} :
    v ∉ (observe a).toForm.freeVars := by
  cases a with
  | none => simp [observe,PosForm.toForm,Form.bot,Form.freeVars,Term.vars]
  | some a => cases h : a.marked <;> simp [observe,h,PosForm.toForm,Form.top,Form.bot,Form.freeVars,Term.vars]

theorem step_free {n k : Nat} (M : Machine n k Int LR) :
    ∀ v ∈ (stepPos M).toForm.freeVars, preVar v ∨ postVar v := by
  intro v h
  rcases split_free h with rfl | ⟨h20,h21,h'⟩
  · exact .inl (.inr (.inl rfl))
  rcases split_free h' with rfl | ⟨h22,h23,h''⟩
  · exact .inl (.inr (.inr rfl))
  rcases free_or.mp h'' with hbase | htab
  · simp [inactive,assign,PosForm.toForm,Form.or,Form.and,Form.freeVars,q0,l0,r0,q1,l1,r1,Term.vars,vars_num] at hbase
    simp only [preVar,postVar,pre,post]
    omega
  · rcases guard_free htab with rfl | hx | ⟨a,hx⟩
    · exact .inl (.inl rfl)
    · contradiction
    · have hh := effect_free hx
      rcases hh with h | h | h | h | h
      · exact h
      all_goals contradiction

theorem event_free {n k : Nat} (M : Machine n k Int LR) :
    ∀ v ∈ (eventPos M).toForm.freeVars, preVar v := by
  intro v h
  rcases split_free h with rfl | ⟨_,h23,h'⟩
  · exact .inr (.inr rfl)
  rcases guard_free h' with rfl | hx | ⟨_,hx⟩
  · exact .inl rfl
  · contradiction
  · exact False.elim (observe_free hx)

/-- The complete arithmetic witness ends at the pre-transition clock, so
no successor observation is needed to decide the mark (including moving H). -/
def positiveAt {n k : Nat} (M : Machine n k Int LR) (clock : Term) : PosForm :=
  tracePrefix (founder M) (stepPos M) (eventPos M) clock

def Event {n k : Nat} (M : Machine n k Int LR) (t : Nat) : Prop :=
  (M.step (M.run t)).2.beep = true

private theorem seq_exact {n k : Nat} (M : Machine n k Int LR) (t : Nat) :
    seq (founder M) (fun r => (fire M r).1) t = RadixLine.run M t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [seq,RadixLine.run,ih]

theorem positiveAt_exact {n k : Nat} (M : Machine n k Int LR)
    (geometry : M.geometry = Geometry.line) (clock : Term) (hc : ∀ v ∈ clock.vars, v < 2)
    (e : Env) : (positiveAt M clock).toForm.holds e ↔ Event M (clock.eval e) := by
  unfold positiveAt Event
  rw [prefix_exact _ _ _ _ hc (fun r => (fire M r).1) (fun r => (fire M r).2.beep = true)
    (step_exact M) (event_exact M) e, seq_exact,run_tick M geometry]

theorem positiveAt_scope {n k : Nat} (M : Machine n k Int LR) (clock : Term)
    (hc : ∀ v ∈ clock.vars, v < 2) : (positiveAt M clock).WellScoped :=
  prefix_scope _ _ _ _ hc (step_scope M) (event_scope M)

theorem positiveAt_free {n k : Nat} (M : Machine n k Int LR) (clock : Term) :
    ∀ v ∈ (positiveAt M clock).toForm.freeVars, v ∈ clock.vars :=
  prefix_free _ _ _ _ (step_free M) (event_free M)

def formulaAt {n k : Nat} (M : Machine n k Int LR) : Form := (positiveAt M (.var 1)).toForm

theorem formulaAt_clockOnly {n k : Nat} (M : Machine n k Int LR) :
    ∀ v ∈ (formulaAt M).freeVars, v = 1 := by
  intro v hv
  simpa [Term.vars] using positiveAt_free M _ v hv

theorem formulaAt_sigma1 {n k : Nat} (M : Machine n k Int LR) : Sigma1Form (formulaAt M) :=
  sigma_of_scoped _ (positiveAt_scope M _ (by simp [Term.vars]))

theorem formulaAt_exact {n k : Nat} (M : Machine n k Int LR)
    (geometry : M.geometry = Geometry.line) (e : Env) :
    (formulaAt M).holds e ↔ Event M (e 1) :=
  positiveAt_exact M geometry _ (by simp [Term.vars]) e

def numeral {n k : Nat} (M : Machine n k Int LR) (t : Nat) : Form :=
  (positiveAt M (.num t)).toForm

theorem numeral_closed {n k : Nat} (M : Machine n k Int LR) (t : Nat) : (numeral M t).freeVars = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro v hv
  simpa [vars_num] using positiveAt_free M _ v hv

theorem numeral_exact {n k : Nat} (M : Machine n k Int LR)
    (geometry : M.geometry = Geometry.line) (t : Nat) : SentenceTrue (numeral M t) ↔ Event M t := by
  have h (e : Env) : (numeral M t).holds e ↔ Event M t := by
    simpa [numeral,eval_num] using positiveAt_exact M geometry (.num t) (by simp [vars_num]) e
  exact ⟨fun he => (h env0).mp (he env0),fun ht e => (h e).mpr ht⟩

/-- External standard-model equivalence and positive internal PA proof.
No assertion that PA proves a global uniform machine simulation. -/
theorem numeral_derives_iff {n k : Nat} (M : Machine n k Int LR)
    (geometry : M.geometry = Geometry.line) (t : Nat) : Derives (numeral M t) ↔ Event M t := by
  constructor
  · intro h
    exact (numeral_exact M geometry t).mp (BeeperPA.pa_sound h)
  · intro h
    exact (positiveAt M (.num t)).sigma1_complete (numeral_closed M t)
      (positiveAt_scope M _ (by simp [vars_num]))
      ((numeral_exact M geometry t).mpr h env0)

end TMLibPA.LineFormula
