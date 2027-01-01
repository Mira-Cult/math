import ParameterFreeReadersPhysical.CoreTyping
namespace ParameterFreeReaders.PhysicalPlacement
open Aperture.Graded.Port
set_option autoImplicit false
set_option linter.unusedSimpArgs false
theorem admittedVal {m : Nat} {q : Plan} {i : Nat} (h : q.CoreValid m)
    (he : q.pool[i]?=some (.val q.goal)) : Admitted m q (.pick i) :=
  Admitted.pick h (by simp [Plan.has,he,Entry.offers])

/-- The actual structural Seal adapter is intrinsically admitted for
every scoped body, rather than checked only on example factors. Its
stored-fold branch uses replay of the earlier fold in its own mask. -/
theorem adapterAdmitted {m : Nat} {q : Plan} {a b : Form}
    (hb : b.fits 1) (hbl : b.level≤m) (ha : a.fits q.depth) (hal : a.level≤m)
    (hm : q.base=true→b.plain ∧ a.plain)
    (he : q.goal=.arr (Form.plug a b) (Form.plug a b))
    (h : q.CoreValid m) : Admitted m q (adapter b a) := by
  induction b generalizing q a with
  | out | slot i=>
    all_goals
      have hc := h.lambda he
      exact Admitted.bind h (by rw [he]; cases q.base <;> rfl)
        (by rw [Plan.childBind,he])
        (admittedVal hc rfl)
  | arr x y ix iy=>
    let u := Form.plug a x
    let v := Form.plug a y
    change q.goal=.arr (.arr u v) (.arr u v) at he
    have hx := (Bool.and_eq_true _ _).mp hb |>.1
    have hy := (Bool.and_eq_true _ _).mp hb |>.2
    have hxl : x.level≤m := Nat.le_trans (Nat.le_max_left ..) hbl
    have hyl : y.level≤m := Nat.le_trans (Nat.le_max_right ..) hbl
    have hmx : q.base=true→x.plain ∧ a.plain := fun e=>⟨((Bool.and_eq_true _ _).mp (hm e).1).1,(hm e).2⟩
    have hmy : q.base=true→y.plain ∧ a.plain := fun e=>⟨((Bool.and_eq_true _ _).mp (hm e).1).2,(hm e).2⟩
    have pu : q.base=true→u.plain := fun e=>Form.plugPlain (hmx e).2 (hmx e).1
    have pv : q.base=true→v.plain := fun e=>Form.plugPlain (hmy e).2 (hmy e).1
    have hg := h.localGoal
    rw [he] at hg
    have huv := hg.arrLeft
    have hu := huv.arrLeft
    have hv := huv.arrRight
    let q1 := q.lambda (.arr u v) (.arr u v)
    have h1 : q1.CoreValid m := h.lambda he
    let q2 := q1.lambda u v
    have h2 : q2.CoreValid m := h1.lambda rfl
    have hu2 : GoalValid m q2.depth q2.base u := hu
    have hv2 : GoalValid m q2.depth q2.base v := hv
    have eV : Admitted m (q2.child (.arr v v)) (adapter y a) :=
      iy hy hyl ha hal hmy rfl (h2.childLocal (hv2.self pv))
    have eF : Admitted m ((q2.child v).child (.arr u v)) (.pick 1) :=
      admittedVal ((h2.childLocal hv2).childLocal huv) rfl
    let q3 := (q2.child v).child u
    have h3 : q3.CoreValid m := (h2.childLocal hv2).childLocal hu2
    have eU : Admitted m (q3.child (.arr u u)) (adapter x a) :=
      ix hx hxl ha hal hmx rfl (h3.childLocal (hu2.self pu))
    have e0 : Admitted m (q3.child u) (.pick 0) := admittedVal (h3.childLocal hu2) rfl
    have eX : Admitted m q3 (.feed u (adapter x a) (.pick 0)) :=
      Admitted.feed h3 (nonflatOfPlain pu) hu2.1 eU e0
    have eY : Admitted m (q2.child v) (.feed u (.pick 1) (.feed u (adapter x a) (.pick 0))) :=
      Admitted.feed (h2.childLocal hv2) (nonflatOfPlain pv) hu2.1 eF eX
    have e2 : Admitted m q2 (.feed v (adapter y a) (.feed u (.pick 1) (.feed u (adapter x a) (.pick 0)))) :=
      Admitted.feed h2 (nonflatOfPlain pv) hv2.1 eV eY
    refine Admitted.bind h (by rw [he]; cases q.base <;> rfl) (r:=q1)
      (by rw [Plan.childBind,he]) ?_
    exact Admitted.bind h1 (by change (!q.base || !(.arr u v : Form).flat)=true; cases q.base <;> rfl) rfl e2
  | closed c ic=>
    change q.goal=.arr (.closed c) (.closed c) at he
    have hf : q.base=false := by
      cases hq : q.base with
      | false=>rfl
      | true=>have := (hm hq).1; contradiction
    let q1 := q.lambda (.closed c) (.closed c)
    have h1 : q1.CoreValid m := h.lambda he
    let q2 := q1.enter c
    have h2 : q2.CoreValid m := h1.enter rfl
    have hc : c.fits 1 := hb
    have hl : c.level≤m := Nat.le_trans (Nat.le_succ _) hbl
    have hy := h2.localGoal
    have hy' : GoalValid m q2.depth false c := hy
    have es : Form.plug (.slot 0) c=c := Form.plugSelf hc
    have eh : (q2.child (.arr c c)).goal=.arr (Form.plug (.slot 0) c) (Form.plug (.slot 0) c) := by simp [es,Plan.child]
    have eb : (.slot 0 : Form).fits q2.depth := by
      simp [Form.fits,q2,q1,Plan.enter,Plan.lambda,Plan.child]
    have eA : Admitted m (q2.child (.arr c c)) (adapter c (.slot 0)) :=
      ic hc hl eb (Nat.zero_le _) (by change false=true→_; simp) eh (h2.childLocal hy'.ordinary)
    have hu : GoalValid m q2.depth false (.closed c) := ⟨hb,hbl,rfl⟩
    have e0 : Admitted m ((q2.child c).child (.closed c)) (.pick 0) :=
      admittedVal ((h2.childLocal hy').childLocal hu) rfl
    have er : Admitted m (q2.child c) (.replay (.closed c) (.pick 0)) :=
      Admitted.replay (h2.childLocal hy') rfl hb (by change 0<q1.depth+1; omega) rfl rfl rfl e0
    have e2 : Admitted m q2 (.feed c (adapter c (.slot 0)) (.replay (.closed c) (.pick 0))) :=
      Admitted.feed h2 rfl hy'.1 eA er
    exact Admitted.bind h (by rw [he]; cases q.base <;> rfl) (by rw [Plan.childBind,he])
      (Admitted.bind h1 (by change (!q.base || !(.closed c : Form).flat)=true; simp [hf]) rfl e2)
  | fold c ic=>
    change q.goal=.arr (.fold c) (.fold c) at he
    have hf : q.base=false := by
      cases hq : q.base with
      | false=>rfl
      | true=>have := (hm hq).1; contradiction
    let q1 := q.lambda (.fold c) (.fold c)
    have h1 : q1.CoreValid m := h.lambda he
    let q2 := q1.store c
    have h2 : q2.CoreValid m := h1.store rfl
    have hc : c.fits 1 := ((Bool.and_eq_true _ _).mp hb).1
    have hp : c.plain := ((Bool.and_eq_true _ _).mp hb).2
    have hl : c.level≤m := by rw [Form.plainLevel hp]; exact Nat.zero_le _
    have hy : GoalValid m q2.depth true c := h2.localGoal
    have es : Form.plug (.slot 0) c=c := Form.plugSelf hc
    have eh : (q2.child (.arr c c)).goal=.arr (Form.plug (.slot 0) c) (Form.plug (.slot 0) c) := by simp [es,Plan.child]
    have eb : (.slot 0 : Form).fits q2.depth := by
      simp [Form.fits,q2,q1,Plan.store,Plan.lambda,Plan.child]
    have eA : Admitted m (q2.child (.arr c c)) (adapter c (.slot 0)) :=
      ic hc hl eb (Nat.zero_le _) (fun _=>⟨hp,rfl⟩) eh (h2.childLocal (hy.plain hp))
    have hu : GoalValid m q2.depth true (.fold c) := ⟨hb,hbl,rfl⟩
    have e0 : Admitted m ((q2.child c).child (.fold c)) (.pick 0) :=
      admittedVal ((h2.childLocal hy).childLocal hu) rfl
    have er : Admitted m (q2.child c) (.replay (.fold c) (.pick 0)) :=
      Admitted.replay (h2.childLocal hy) (FormPlainNonflat hp) hb (by change 0<q1.depth+1; omega) rfl rfl rfl e0
    have e2 : Admitted m q2 (.feed c (adapter c (.slot 0)) (.replay (.fold c) (.pick 0))) :=
      Admitted.feed h2 (FormPlainNonflat hp) hy.1 eA er
    exact Admitted.bind h (by rw [he]; cases q.base <;> rfl) (by rw [Plan.childBind,he])
      (Admitted.bind h1 (by change (!q.base || !(.fold c : Form).flat)=true; simp [hf]) rfl e2)

#print axioms adapterAdmitted

theorem PoolMark.mapRaise (ctx : List PoolMark) :
    (ctx.map PoolMark.raise).map PoolMark.entry=(ctx.map PoolMark.entry).map Entry.raise := by
  rw [List.map_map,List.map_map]
  apply List.map_congr_left
  intro x _
  exact x.entryRaise

theorem PoolMark.mapFreeze (ctx : List PoolMark) :
    (ctx.map PoolMark.freeze).map PoolMark.entry=(ctx.map PoolMark.entry).map Entry.freeze := by
  rw [List.map_map,List.map_map]
  apply List.map_congr_left
  intro x _
  exact x.entryFreeze


/-- Every genuinely locally checked CPS term compiles to an admitted
static factor plan at finite width. The proof uses the original
factor compiler, including its recursively constructed Seal adapter. -/
theorem factorComplete {m : Nat} {ir : IR} {ctx : List PoolMark} {q : Plan}
    (hq : q.CoreValid m)
    (hg : q.goal=ir.form)
    (hp : q.pool=ctx.map PoolMark.entry)
    (h : ir.checkedCore false m q.depth q.base ctx) :
    ∃ f, factor ctx ir=some f ∧ Admitted m q f := by
  induction ir generalizing ctx q with
  | var i a =>
    obtain ⟨j,hj⟩:=h.2
    refine ⟨.pick j,by simp [factor,hj],admittedVal hq ?_⟩
    rw [hp,hg]
    exact findMarkEntry hj
  | lam i a t ih =>
    obtain ⟨hm,ha,ht⟩:=h.2
    have e : q.goal=.arr a t.form := hg
    let r:=q.lambda a t.form
    obtain ⟨f,hf,af⟩:=ih (hq.lambda e) (q:=r) (ctx:=.val i a::ctx) rfl
      (by simp [r,Plan.lambda,Plan.child,hp,PoolMark.entry]) ht
    refine ⟨.bind f,by simp [factor,hf],Admitted.bind hq (hg.symm ▸ hm) ?_ af⟩
    rw [Plan.childBind,e]
  | app f x ihf ihx =>
    obtain ⟨hm,hf,hx,he⟩:=h.2
    have e : f.form=.arr x.form q.goal := by rw [hg]; exact he
    obtain ⟨tf,ef,af⟩:=ihf (hq.childLocal (show GoalValid m q.depth q.base (.arr x.form q.goal) from e ▸ checkedGoal hf))
      e.symm hp hf
    obtain ⟨tx,ex,ax⟩:=ihx (hq.childLocal (checkedGoal hx)) rfl hp hx
    exact ⟨.feed x.form tf tx,by simp [factor,ef,ex],Admitted.feed hq (hg.symm ▸ hm) (checkedGoal hx).1 af ax⟩
  | gen stored t ih =>
    obtain ⟨hm,ht⟩:=h.2
    cases stored with
    | false =>
      have e : q.goal=.closed t.form := hg
      let r:=q.enter t.form
      obtain ⟨f,hf,af⟩:=ih (hq.enter e) (q:=r) (ctx:=ctx.map PoolMark.raise) rfl
        (by rw [PoolMark.mapRaise]; simp [r,Plan.enter,hp]) ht
      refine ⟨.bind f,by simp [factor,hf],Admitted.bind hq (by simp [hm]) ?_ af⟩
      rw [Plan.childBind,e]
    | true =>
      have e : q.goal=.fold t.form := hg
      let r:=q.store t.form
      obtain ⟨f,hf,af⟩:=ih (hq.store e) (q:=r) (ctx:=ctx.map PoolMark.freeze) rfl
        (by rw [PoolMark.mapFreeze]; simp [r,Plan.store,hp]) ht
      refine ⟨.bind f,by simp [factor,hf],Admitted.bind hq (by simp [hm]) ?_ af⟩
      rw [Plan.childBind,e]
  | spec t a ih =>
    obtain ⟨hm,ha,ht,⟨b,eb⟩,mask⟩:=h.2
    have hB:=bodyBounds (checkedGoal ht) eb
    have ge : q.goal=Form.plug a b := by simp [hg,IR.form,eb]
    have mask' : q.base=true→b.plain ∧ a.plain := by
      intro e
      rw [e] at mask
      have h' : t.form.flat ∧ a.plain := by simpa using mask
      exact ⟨hB.2.2 h'.1,h'.2⟩
    have plain : q.base=true→q.goal.plain := by
      intro e; rw [ge]
      exact Form.plugPlain (mask' e).2 (mask' e).1
    let qa:=q.child (.arr q.goal q.goal)
    have hA : qa.CoreValid m := hq.childLocal (hq.localGoal.self plain)
    have eA : Admitted m qa (adapter b a) :=
      adapterAdmitted (q:=qa) (a:=a) (b:=b) hB.1 hB.2.1 ha.1 ha.2.1 mask'
        (by change Form.arr q.goal q.goal=Form.arr (Form.plug a b) (Form.plug a b); rw [ge]) hA
    obtain ⟨ft,et,certT⟩:=ih (hq.childLocal (checkedGoal ht)) rfl hp ht
    have eS : Admitted m (q.child q.goal) (.seal t.form a ft) :=
      Admitted.seal (hq.childLocal hq.localGoal) (hg.symm ▸ hm) (checkedGoal ht).1 ha.1 ha.2.1 mask ge eb certT
    refine ⟨.feed (Form.plug a b) (adapter b a) (.seal t.form a ft),by simp [factor,eb,et],?_⟩
    rw [←ge]
    exact Admitted.feed hq (hg.symm ▸ hm) hq.goalFits eA eS
  | port t ih =>
    obtain ⟨_,hm,he,ht,⟨j,hj⟩⟩:=h.2
    have h0 : q.goal=.out := hg
    obtain ⟨ft,et,certT⟩:=ih (hq.childLocal (checkedGoal ht)) rfl hp ht
    have hreq : GoalValid m q.depth q.base (.arr t.form q.goal) :=
      (checkedGoal ht).arr hq.localGoal (by simp [hm])
    have hP : Admitted m (q.child (.arr t.form q.goal)) (.pick j) :=
      Admitted.pick (hq.childLocal hreq) (by
        simp [Plan.has,Plan.child,hp,findMarkEntry hj,PoolMark.entry,Entry.offers,he,h0,Form.request])
    exact ⟨.feed t.form (.pick j) ft,by simp [factor,et,hj],Admitted.feed hq (by simp [hm]) (checkedGoal ht).1 hP certT⟩
  | endMark =>
    obtain ⟨_,hm,⟨j,hj⟩⟩:=h.2
    have h0 : q.goal=.out := hg
    exact ⟨.pick j,by simp [factor,hj],Admitted.pick hq (by
      simp [Plan.has,hp,findMarkEntry hj,PoolMark.entry,Entry.offers,h0])⟩
  | draw => exact False.elim (by have k:=h.2.1; contradiction)
  | num | recur | prim => exact False.elim h.2

theorem checkedRootAdmitted {m : Nat} {t : IR}
    (h : t.form=.out) (hc : t.checkedCore false m 0 false [.port]) :
    ∃ f, factor [.port] t=some f ∧ Nonempty (TypedFactor m (Plan.initial f.height) f) := by
  have hq : (Plan.initial 0).CoreValid m := ⟨rfl,Nat.zero_le _,rfl,by
    intro e he; have : e=Entry.port := by simpa [Plan.initial] using he
    subst e; rfl⟩
  exact factorComplete hq h.symm rfl hc

#print axioms factorComplete
#print axioms checkedRootAdmitted

end ParameterFreeReaders.PhysicalPlacement
