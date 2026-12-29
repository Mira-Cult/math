import SourceProofTransport.Source.StockNatCovFrame

/-! Full typed arbitrary authored matrix traversal relative only to the
exact initial scope frame, not a scheduled/formatted result or any
logical-normalization oracle. -/
namespace StockNatCovOfFrame
open Z3Source RichGentzen RichGentzen.Signed StockGroundTarget StockGroundSource
open StockNatMatrixCov StockNatCovFrame StockNatCovInduction StockNatCovBinders
open StockNatCovAtomicFrame StockFiniteFormulaType StockShapeWell
open StockLinkedNumberTotal (memAt)

theorem natTerm {c : Ctx} {x : Tm} (h : x.has c .nat = true) :
    ∃ a, x = .num a ∧ a.wf c = true := by
  obtain ⟨W,T⟩ := (Z3Source.OpenWf.tm_has x c .nat).mp h
  cases x with
  | num a => exact ⟨a,rfl,W⟩
  | setVar s i => cases T

theorem setTerm {c : Ctx} {x : Tm} {s : SortTy} (h : x.has c (.set s) = true) :
    ∃ i, x = .setVar s i ∧ c.allows (.set s) = true ∧ i < c.depth (.set s) := by
  obtain ⟨W,T⟩ := (Z3Source.OpenWf.tm_has x c (.set s)).mp h
  cases x with
  | num a => cases T
  | setVar t i =>
    have e : t = s := SortTy.set.inj T
    subst t
    obtain ⟨v,b⟩ := Bool.and_eq_true_iff.mp W
    exact ⟨i,rfl,v,of_decide_eq_true b⟩

theorem eqCap {k : Nat} {c : Ctx} {H : Frame} {C : Br} {i j : Nat} {s : SortTy} {x y : Tm}
    (G : Good k c C H) (wf : well k C = true) (sx : x.has c s = true) (sy : y.has c s = true)
    (ports : Ports H (.eq s x y) C i j) : Cap k H (.eq s x y) C := by
  cases s with
  | nat =>
    obtain ⟨a,rfl,ha⟩ := natTerm sx
    obtain ⟨b,rfl,hb⟩ := natTerm sy
    have p : 0 < k := by have h := G.minimum; omega
    exact eqFromFrame p wf G.nums (StockKnownNumberTotal.usedInScope c a ha)
      (StockKnownNumberTotal.usedInScope c b hb) ports
  | set t =>
    have apart : SortTy.set t ≠ .nat := by intro h; cases h
    have eX := higherStable G sx apart
    have eY := higherStable G sy apart
    have exactBoth : l H (.eq (.set t) x y) = r H (.eq (.set t) x y) := by
      change E.equality (.set t) (obj H.namesL x) (obj H.namesL y) = _
      rw [eX,eY]
      rfl
    exact .eqStill (fun _ _ h _ _ => apart h) exactBoth ((well_iff.mp wf) _ (memAt ports.a))

theorem memCap {k : Nat} {c : Ctx} {H : Frame} {C : Br} {i j : Nat} {s : SortTy} {x y : Tm}
    (G : Good k c C H) (wf : well k C = true) (sx : x.has c s = true) (sy : y.has c (.set s) = true)
    (ports : Ports H (.mem s x y) C i j) : Cap k H (.mem s x y) C := by
  cases s with
  | nat =>
    obtain ⟨u,rfl,hu⟩ := natTerm sx
    obtain ⟨v,rfl,allow,find⟩ := setTerm sy
    have ne : SortTy.real ≠ .nat := by decide
    have p : 0 < k := by have h := G.minimum; omega
    exact memberFromFrame p wf G.nums (StockKnownNumberTotal.usedInScope c u hu) ports
      (G.stable ne v) (StockNatCovGuardFrame.test.mp (G.guards ne allow find)) (G.closedL .real v)
  | set t =>
    have apart : SortTy.set t ≠ .nat := by intro h; cases h
    have eX := higherStable G sx apart
    have eY := higherStable G sy (show SortTy.set (.set t) ≠ .nat from by intro h; cases h)
    have exactBoth : l H (.mem (.set t) x y) = r H (.mem (.set t) x y) := by
      change E.ap (obj H.namesL y) (obj H.namesL x) = _
      rw [eX,eY]
      rfl
    exact .memStill (fun _ _ h _ _ => apart h) exactBoth ((well_iff.mp wf) _ (memAt ports.a))

theorem allAdvance {k : Nat} {c : Ctx} {H : Frame} {C : Br} {s : SortTy} {a : Fm}
    (G : Good k c C H) (wf : well k C = true) (allow : c.allows s = true)
    (body : a.wf (c.push s) = true) :
    let w := aName s C
    let D := ae H s a C
    Anchor k H s w ∧ Good k (c.push s) D (H.enter s w D 5) ∧ well k D = true := by
  let w := aName s C
  let D := ae H s a C
  let g := E.guard s w
  let l := E.plug w 0 (allL H s a)
  let r := E.plug w 0 (allR H s a)
  let P := [pos l,neg (.neg l),neg (.conj g (.neg l)),pos (.arr g l),
    neg r,pos g,pos (.neg r),pos (.conj g (.neg r)),neg (.arr g r)]
  have fit : s.level < k := G.length ▸ (of_decide_eq_true allow : s.level < c.length)
  have trG : OK k [] g .fm := guard G.minimum fit (.p fit)
  have old : Good k c D H := G.later P
  have installed := old.push s (bound C) 5 fit (by change 5 < (P++C).length; simp [P]) rfl
  have pivot : Anchor k H s w := ⟨fit,trG,G.closedL,G.closedR⟩
  have yl := (well_iff.mp wf)
  let N := H.enter s w D 5
  have hwL : OK k [] (form N.namesL a) .fm := installed.L.form G.minimum installed.length body
  have hwR : OK k [] (form N.namesR a) .fm := installed.R.form G.minimum installed.length body
  have rl : l = form N.namesL a := by
    change _ = form (StockNominalShells.push H.namesL s w) a
    rw [pushEq]
    exact formOpen H.namesL G.closedL s w trivial a
  have rr : r = form N.namesR a := by
    change _ = form (StockNominalShells.push H.namesR s w) a
    rw [pushEq]
    exact formOpen H.namesR G.closedR s w trivial a
  have tl : OK k [] l .fm := rl.symm ▸ hwL
  have tr : OK k [] r .fm := rr.symm ▸ hwR
  have wc : typed k D := consPos (consNeg (consNeg (consPos
    (consNeg (consPos (consPos (consPos (consNeg yl (arr trG tr))
      (.conj trG (.neg tr))) (.neg tr)) trG) tr) (arr trG tl)) (.conj trG (.neg tl))) (.neg tl)) tl
  exact ⟨pivot,installed,well_iff.mpr wc⟩

theorem exAdvance {k : Nat} {c : Ctx} {H : Frame} {C : Br} {s : SortTy} {a : Fm} {i j : Nat}
    (G : Good k c C H) (wf : well k C = true) (allow : c.allows s = true)
    (body : a.wf (c.push s) = true) (ports : Ports H (.ex s a) C i j) :
    let w := eName H s a C
    let D := ee H s a C
    Anchor k H s w ∧ Good k (c.push s) D (H.enter s w D 4) ∧ well k D = true := by
  let w := eName H s a C
  let D := ee H s a C
  let g := E.guard s w
  let l := E.plug w 0 (allL H s a)
  let r := E.plug w 0 (allR H s a)
  let uL := E.all s.level (.neg (.conj (.guard s (.slot 0)) (allL H s a)))
  let uR := E.all s.level (.neg (.conj (.guard s (.slot 0)) (allR H s a)))
  let P := [neg r,neg (.conj g r),pos (.neg (.conj g r)),pos uR,
    pos g,pos l,pos (.conj g l),neg (.neg (.conj g l)),neg uL]
  have fit : s.level < k := G.length ▸ (of_decide_eq_true allow : s.level < c.length)
  have trG : OK k [] g .fm := guard G.minimum fit (.p fit)
  have old : Good k c D H := G.later P
  have installed := old.push s (bound (neg uL::C)) 4 fit (by change 4 < (P++C).length; simp [P]) rfl
  have pivot : Anchor k H s w := ⟨fit,trG,G.closedL,G.closedR⟩
  let yl := well_iff.mp wf
  have tuL : OK k [] uL .fm := by
    have z : OK k [] (.neg uL) .fm := yl _ (memAt ports.a)
    cases z with | neg p => exact p
  have tuR : OK k [] uR .fm := by
    have z : OK k [] (.neg uR) .fm := yl _ (memAt ports.b)
    cases z with | neg p => exact p
  let N := H.enter s w D 4
  have hwL : OK k [] (form N.namesL a) .fm := installed.L.form G.minimum installed.length body
  have hwR : OK k [] (form N.namesR a) .fm := installed.R.form G.minimum installed.length body
  have rl : l = form N.namesL a := by
    change _ = form (StockNominalShells.push H.namesL s w) a
    rw [pushEq]
    exact formOpen H.namesL G.closedL s w trivial a
  have rr : r = form N.namesR a := by
    change _ = form (StockNominalShells.push H.namesR s w) a
    rw [pushEq]
    exact formOpen H.namesR G.closedR s w trivial a
  have tl : OK k [] l .fm := rl.symm ▸ hwL
  have tr : OK k [] r .fm := rr.symm ▸ hwR
  have wc : typed k D := consNeg (consNeg (consPos (consPos
    (consPos (consPos (consPos (consNeg (consNeg yl tuL)
      (.neg (.conj trG tl))) (.conj trG tl)) tl) trG) tuR) (.neg (.conj trG tr))) (.conj trG tr)) tr
  exact ⟨pivot,installed,well_iff.mpr wc⟩


theorem cap {k : Nat} (a : Fm) :
    ∀ {c : Ctx} {C : Br} {H : Frame} {i j : Nat}, Good k c C H →
      well k C = true → a.wf c = true → Ports H a C i j → Cap k H a C := by
  induction a with
  | bot => intro c C H i j h w source ports; exact .bot
  | eq t x y =>
    intro c C H i j G w a ports
    have e := Bool.and_eq_true_iff.mp a
    exact eqCap G w (Bool.and_eq_true_iff.mp e.1).2 e.2 ports
  | mem t x y =>
    intro c C H i j G w a ports
    have e := Bool.and_eq_true_iff.mp a
    exact memCap G w (Bool.and_eq_true_iff.mp e.1).2 e.2 ports
  | neg f ih =>
    intro c C H i j G w h ports
    have eL := G.L.form G.minimum G.length (show f.wf c = true from h)
    have eR := G.R.form G.minimum G.length (show f.wf c = true from h)
    let P := [pos (r H f),neg (l H f)]
    exact .neg (ih (i := 0) (j := 1) ((G.later P).flip)
      (well_iff.mpr (consPos (consNeg (well_iff.mp w) eL) eR)) h ⟨rfl,rfl⟩)
  | and f g il ir =>
    intro c C H i j G w a ports
    obtain ⟨fl,fr⟩ := Bool.and_eq_true_iff.mp a
    have lf := G.L.form G.minimum G.length fl
    have lg := G.L.form G.minimum G.length fr
    have rf := G.R.form G.minimum G.length fl
    have rg := G.R.form G.minimum G.length fr
    let P := [neg (r H f),pos (l H f),pos (l H g)]
    let Q := [neg (r H g),pos (l H f),pos (l H g)]
    have D := consPos (consPos (well_iff.mp w) lg) lf
    exact .conj (il (i := 1) (j := 0) (G.later P) (well_iff.mpr (consNeg D rf)) fl ⟨rfl,rfl⟩)
      (ir (i := 2) (j := 0) (G.later Q) (well_iff.mpr (consNeg D rg)) fr ⟨rfl,rfl⟩)
  | imp f g il ir =>
    intro c C H i j G w a ports
    obtain ⟨fl,fr⟩ := Bool.and_eq_true_iff.mp a
    have lf := G.L.form G.minimum G.length fl
    have lg := G.L.form G.minimum G.length fr
    have rf := G.R.form G.minimum G.length fl
    have rg := G.R.form G.minimum G.length fr
    let P := [pos (r H f),pos (.neg (r H g)),
      pos (.conj (r H f) (.neg (r H g))),neg (.conj (l H f) (.neg (l H g)))]
    have D : typed k (P++C) := consPos (consPos (consPos
      (consNeg (well_iff.mp w) (.conj lf (.neg lg))) (.conj rf (.neg rg))) (.neg rg)) rf
    let F := neg (l H f)::P
    let J := neg (r H g)::pos (l H g)::neg (.neg (l H g))::P
    exact .imp (il (i := 1) (j := 0) (G.later F).flip
      (well_iff.mpr (consNeg D lf)) fl ⟨rfl,rfl⟩)
      (ir (i := 1) (j := 0) (G.later J)
        (well_iff.mpr (consNeg (consPos (consNeg D (.neg lg)) lg) rg)) fr ⟨rfl,rfl⟩)
  | or f g il ir =>
    intro c C H i j G w a ports
    obtain ⟨fl,fr⟩ := Bool.and_eq_true_iff.mp a
    have lf := G.L.form G.minimum G.length fl
    have lg := G.L.form G.minimum G.length fr
    have rf := G.R.form G.minimum G.length fl
    have rg := G.R.form G.minimum G.length fr
    let P := [pos (.neg (r H f)),pos (.neg (r H g)),
      pos (.conj (.neg (r H f)) (.neg (r H g))),neg (.conj (.neg (l H f)) (.neg (l H g)))]
    have D : typed k (P++C) := consPos (consPos (consPos
      (consNeg (well_iff.mp w) (.conj (.neg lf) (.neg lg))) (.conj (.neg rf) (.neg rg))) (.neg rg)) (.neg rf)
    let F := neg (r H f)::pos (l H f)::neg (.neg (l H f))::P
    let J := neg (r H g)::pos (l H g)::neg (.neg (l H g))::P
    exact .disj (il (i := 1) (j := 0) (G.later F)
      (well_iff.mpr (consNeg (consPos (consNeg D (.neg lf)) lf) rf)) fl ⟨rfl,rfl⟩)
      (ir (i := 1) (j := 0) (G.later J)
        (well_iff.mpr (consNeg (consPos (consNeg D (.neg lg)) lg) rg)) fr ⟨rfl,rfl⟩)
  | all s f ih =>
    intro c C H i j G w a ports
    obtain ⟨allow,body⟩ := Bool.and_eq_true_iff.mp a
    obtain ⟨fresh,G',wf⟩ := allAdvance G w allow body
    exact .all fresh (ih G' wf body (allPorts fresh))
  | ex s f ih =>
    intro c C H i j G w a ports
    obtain ⟨allow,body⟩ := Bool.and_eq_true_iff.mp a
    obtain ⟨fresh,G',wf⟩ := exAdvance G w allow body ports
    exact .ex fresh (ih G' wf body (exPorts fresh))

theorem solveOriginalScope {k : Nat} {c : Ctx} {H : Frame} {C : Br} {a : Fm} {i j : Nat}
    (G : Good k c C H) (wf : well k C = true) (W : a.wf c = true) (p : Ports H a C i j) :
    ∃ plan t, prepare H a C i j = some plan ∧ solve k C plan = some t ∧ t.audit k C = true :=
  serves G.minimum wf (cap a G wf W p) p

end StockNatCovOfFrame
