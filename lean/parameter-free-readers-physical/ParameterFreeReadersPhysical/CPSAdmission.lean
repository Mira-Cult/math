import ParameterFreeReadersPhysical.CoreTyping
namespace ParameterFreeReaders.PhysicalPlacement
open Aperture.Graded.Port
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
local infixr:55 " ⇒ " => Form.arr
local infixl:65 " @@" => IR.app
theorem Cfit (a : Form) (n : Nat) : (C a).fits n=a.fits n := by simp [C,Form.fits]
theorem Clevel (a : Form) : (C a).level=a.level := by simp [C,Form.level]
theorem Cplain (a : Form) : (C a).plain=a.plain := by simp [C,Form.plain]

theorem Vfit (a : Form) (n : Nat) : (V a).fits n=a.fits n := by
  induction a generalizing n with
  | out | slot=>rfl
  | arr a b ia ib=>simp [V,Form.fits,Cfit,ia,ib]
  | closed a ih=>simp [V,Form.fits,Cfit,ih]
  | fold a ih=>
    have ep : (V a).plain=a.plain := by
      clear ih
      induction a with
      | out | slot=>rfl
      | arr a b ia ib=>simp [V,Form.plain,Cplain,ia,ib]
      | closed | fold=>rfl
    simp [V,Form.fits,Cfit,Cplain,ih,ep]

theorem Vlevel (a : Form) : (V a).level=a.level := by induction a <;> simp_all [V,Form.level,Clevel]
theorem Vplain (a : Form) : (V a).plain=a.plain := by induction a <;> simp_all [V,Form.plain,Cplain]
theorem Vflat (a : Form) : (V a).flat=a.flat := by cases a <;> rfl

theorem Vraise (a : Form) : (V a).raise=V a.raise := by
  induction a with
  | arr a b ia ib=>simp [V,Form.raise,C,ia,ib]
  | _=>rfl

theorem Vplug (a b : Form) : Form.plug (V a) (V b)=V (Form.plug a b) := by
  induction b with
  | arr x y ix iy=>simp [V,Form.plug,C,ix,iy]
  | _=>rfl

theorem Vcheck {m n : Nat} {base : Bool} {a : Form} (h : GoalValid m n base a) :
    GoalValid m n base (V a) :=
  ⟨by simpa only [Vfit] using h.1,by simpa only [Vlevel] using h.2.1,by simpa only [Vplain,Vflat] using h.2.2⟩

theorem outGoal (m n : Nat) (base : Bool) : GoalValid m n base .out :=
  ⟨rfl,Nat.zero_le _,by cases base <;> rfl⟩

theorem arrowOut {m n : Nat} {base : Bool} {a : Form}
    (h : GoalValid m n base a) (hp : base=true→a.plain) : GoalValid m n base (.arr a .out) :=
  h.arr (outGoal m n base) (fun e=>⟨hp e,rfl⟩)

theorem Ccheck {m n : Nat} {base : Bool} {a : Form}
    (h : GoalValid m n base a) (hp : base=true→a.plain) : GoalValid m n base (C a) :=
  arrowOut (arrowOut h hp) (fun e=>by simp [Form.plain,hp e])

theorem fromArrowPlain {m n : Nat} {base : Bool} {a b : Form}
    (h : GoalValid m n base (.arr a b)) : base=true→a.plain ∧ b.plain :=
  fun e=>by subst base; exact h.arrPlain

def PoolMark.VMap : PoolMark→PoolMark
  | .val i a=>.val i (V a)
  | .port=>.port
  | .dead=>.dead

theorem PoolMark.VMapRaise (p : PoolMark) : p.raise.VMap=p.VMap.raise := by
  cases p with
  | val i a=>simp [PoolMark.raise,PoolMark.VMap,Vraise]
  | _=>rfl

theorem PoolMark.VMapFreeze (p : PoolMark) : p.freeze.VMap=p.VMap.freeze := by
  cases p with
  | val i a=>cases a <;> rfl
  | _=>rfl

theorem mapRelExtend {ctx target : List PoolMark} {i : Nat} {a : Form}
    (rel : ∀ e∈ctx,e.VMap∈target) :
    ∀ e∈(.val i a::ctx), e.VMap∈(.val i (V a)::target) := by
  intro e he
  cases List.mem_cons.mp he with
  | inl h=>subst e; simp [PoolMark.VMap]
  | inr h=>exact List.mem_cons_of_mem _ (rel _ h)

theorem mapRelWeaken {ctx target target' : List PoolMark}
    (rel : ∀ e∈ctx,e.VMap∈target) (sub : ∀ e∈target,e∈target') :
    ∀ e∈ctx,e.VMap∈target' := fun e h=>sub _ (rel e h)

theorem mapRelGen {ctx target : List PoolMark} {s : Bool}
    (rel : ∀ e∈ctx,e.VMap∈target) :
    ∀ e∈ctx.map (if s then PoolMark.freeze else PoolMark.raise),
      e.VMap∈target.map (if s then PoolMark.freeze else PoolMark.raise) := by
  intro e he
  obtain ⟨x,hx,rfl⟩:=List.mem_map.mp he
  cases s with
  | false=>exact List.mem_map.mpr ⟨x.VMap,rel x hx,(PoolMark.VMapRaise x).symm⟩
  | true=>exact List.mem_map.mpr ⟨x.VMap,rel x hx,(PoolMark.VMapFreeze x).symm⟩

theorem checkedMapVar {m n : Nat} {base : Bool} {ctx target : List PoolMark} {i : Nat} {a : Form}
    (h : (IR.var i a).checkedCore true m n base ctx)
    (rel : ∀ e∈ctx,e.VMap∈target) :
    (IR.var i (V a)).checkedCore false m n base target := by
  obtain ⟨j,hj⟩:=h.2
  exact checkedVar (Vcheck h.1) (rel _ (findMarkMem hj))

theorem lamMRun (a : Form) (f : IR→Build IR) (s : Nat) :
    (lamM a f).run s = let (b,r):=(f (.var s a)).run (s+1); (.lam s a b,r) := rfl

#print axioms Vfit
#print axioms Vplug
#print axioms checkedMapVar

theorem findMarkIff {p : PoolMark} {ctx : List PoolMark} :
    (∃ j, findMark p ctx=some j) ↔ p∈ctx :=
  ⟨fun ⟨_j,h⟩=>findMarkMem h,findMarkSome⟩

/-- Exact named syntax of the original restricted raw-reply conversion.
The fresh names are symbolic: this proves every source state seed. -/
def converter (i s : Nat) : IR :=
  let k0 := IR.var s (V ((X⇒X)⇒X⇒X)⇒.out)
  let f := IR.var (s+1) (X⇒C X)
  let k1 := IR.var (s+2) ((X⇒C X)⇒.out)
  let x := IR.var (s+3) X
  let h := IR.var (s+4) (X⇒.out)
  let c := IR.var (s+5) (X⇒.out)
  let y := IR.var (s+6) X
  let step := IR.lam (s+5) (X⇒.out) (.lam (s+6) X (f@@y@@c))
  let body := .spec (.var i N) (X⇒.out)@@step@@h@@x
  let xx := IR.lam (s+3) X (.lam (s+4) (X⇒.out) body)
  let ff := IR.lam (s+1) (X⇒C X) (.lam (s+2) ((X⇒C X)⇒.out) (k1@@xx))
  .gen true (.lam s (V ((X⇒X)⇒X⇒X)⇒.out) (k0@@ff))

theorem convertExact (i s : Nat) :
    ((convert (.var i N)).run s).1=converter i s := rfl

theorem converterForm (i s : Nat) : (converter i s).form=V N := rfl

theorem converterCheckedSmall (i s m n : Nat) :
    (converter i s).checkedCore false m n false [.val i N] := by
  simp [converter,IR.checkedCore,IR.form,GoalValid,Form.numeral,N,X,V,C,
    Form.fits,Form.level,Form.plain,Form.flat,Form.plug,Form.body,
    PoolMark.freeze,findMarkIff,Nat.zero_le]

theorem convertChecked {i s m n : Nat} {ctx : List PoolMark} (hm : PoolMark.val i N∈ctx) :
    (((convert (.var i N)).run s).1).checkedCore false m n false ctx ∧
    ((convert (.var i N)).run s).1.form=V N := by
  rw [convertExact]
  exact ⟨checkedWeakening (converterCheckedSmall i s m n) (by intro e h; have e':=List.mem_singleton.mp h; subst e; exact hm),
    converterForm i s⟩

#print axioms convertExact
#print axioms convertChecked

theorem checkedCons {ch : Bool} {m n : Nat} {base : Bool} {ctx : List PoolMark} {t : IR}
    (h : t.checkedCore ch m n base ctx) (e : PoolMark) : t.checkedCore ch m n base (e::ctx) :=
  checkedWeakening h (fun _ h=>List.mem_cons_of_mem _ h)

theorem checkedFreshVar {ch : Bool} {m n : Nat} {base : Bool} {ctx : List PoolMark} {a : Form}
    (i : Nat) (h : GoalValid m n base a) : (IR.var i a).checkedCore ch m n base (.val i a::ctx) :=
  checkedVar h (by simp)

theorem cpsLamRun (i : Nat) (a : Form) (t k : IR) (s : Nat) :
    (cps (.lam i a t) k).run s=
      let w:=(cps t (.var s (V t.form⇒.out))).run (s+1)
      (k@@.lam i (V a) (.lam s (V t.form⇒.out) w.1),w.2) := rfl

theorem cpsAppRun (f x k : IR) (s : Nat) :
    (cps (.app f x) k).run s=
      let h':=IR.lam (s+1) (V x.form) ((.var s (V f.form))@@(.var (s+1) (V x.form))@@k)
      let w:=(cps x h').run (s+2)
      (cps f (.lam s (V f.form) w.1)).run w.2 := rfl

theorem cpsGenRun (stored : Bool) (t k : IR) (s : Nat) :
    (cps (.gen stored t) k).run s=
      let w:=(cps t (.var s (V t.form⇒.out))).run (s+1)
      (k@@.gen stored (.lam s (V t.form⇒.out) w.1),w.2) := rfl

theorem cpsSpecRun {t : IR} (a : Form) (k : IR) (s : Nat) (h : ∀ i f, t≠.var i f) :
    (cps (.spec t a) k).run s=
      (cps t (.lam s (V t.form) ((.spec (.var s (V t.form)) (V a))@@k))).run (s+1) := by
  cases t <;> first | rfl | exact False.elim (h _ _ rfl)

theorem cpsDrawRun (k : IR) (s : Nat) :
    (cps .draw k).run s=
      let w:=(convert (.var s N)).run (s+1)
      (.port (.lam s N (k@@w.1)),w.2) := rfl

theorem applyForm {f x : IR} {a : Form} (he : f.form=.arr x.form a) :
    (IR.app f x).form=a := by simp [IR.form,he]

theorem callOut {m n : Nat} {base : Bool} {ctx : List PoolMark} {k x : IR}
    (hk : k.checkedCore false m n base ctx) (hx : x.checkedCore false m n base ctx)
    (he : k.form=.arr x.form .out) :
    (k@@x).checkedCore false m n base ctx ∧ (k@@x).form=.out :=
  ⟨checkedApp hk hx he,applyForm he⟩

theorem vSpecForm {t : IR} {a b : Form} (e : t.form.body=some b) :
    (V t.form).body=some (C (V b)) := by
  cases h : t.form <;> simp [Form.body,h,V] at e ⊢
  all_goals subst b; rfl

theorem vSpecResult {t : IR} {a b : Form} (e : t.form.body=some b) :
    (IR.spec (.var 0 (V t.form)) (V a)).form=C (V (IR.spec t a).form) := by
  simp [IR.form,vSpecForm (a:=a) e,e,Form.plug,C,Vplug]

/-- Check the specialization part used by both immediate and general
CPS opening clauses. The body of a translated universal is the
continuation type of the original specialized value. -/
theorem checkedOpenCall {m n : Nat} {base : Bool} {ctx : List PoolMark} {t u k : IR} {a b : Form}
    (hu : u.checkedCore false m n base ctx) (huf : u.form=V t.form)
    (hk : k.checkedCore false m n base ctx)
    (hkf : k.form=.arr (V (IR.spec t a).form) .out)
    (ha : GoalValid m n base a) (eb : t.form.body=some b)
    (hm : (!base || (t.form.flat && a.plain))=true) :
    (IR.app (.spec u (V a)) k).checkedCore false m n base ctx ∧
    (IR.app (.spec u (V a)) k).form=.out := by
  have hB : u.form.body=some (C (V b)) := by rw [huf]; exact vSpecForm (a:=a) eb
  have hmask : (!base || (u.form.flat && (V a).plain))=true := by rwa [huf,Vflat,Vplain]
  have hc:=checkedSpec hu (Vcheck ha) hB hmask
  have he : (IR.spec u (V a)).form=C (V (IR.spec t a).form) := by
    simp [IR.form,hB,eb,Form.plug,C,Vplug]
  have hh : (IR.spec u (V a)).form=.arr k.form .out := by rw [he,hkf,C]
  exact callOut hc hk hh

/-- The actual original named, optimized Church-to-CPS compiler
preserves every local physical type and mask check. An arbitrary
target environment may contain additional old values, but it must
implement the source value context and expose the port outside a
stored fold. -/
theorem cpsChecked {m n : Nat} {base : Bool} {ctx target : List PoolMark} {t k : IR} (s : Nat)
    (ht : t.checkedCore true m n base ctx)
    (hk : k.checkedCore false m n base target)
    (hkf : k.form=.arr (V t.form) .out)
    (rel : ∀ e∈ctx,e.VMap∈target)
    (port : base=false→PoolMark.port∈target) :
    ((cps t k).run s).1.checkedCore false m n base target ∧
    ((cps t k).run s).1.form=.out := by
  induction t generalizing n base ctx target k s with
  | var i a =>
    change (k@@.var i (V a)).checkedCore false m n base target ∧ (k@@.var i (V a)).form=.out
    exact callOut hk (checkedMapVar ht rel) hkf
  | lam i a t ih =>
    rw [cpsLamRun]; dsimp only
    obtain ⟨_,ha,ht'⟩:=ht.2
    have hplain := fromArrowPlain (checkedGoal ht)
    have hpa : base=true→(V a).plain := fun e=>by simpa [Vplain] using (hplain e).1
    have hpb : base=true→(V t.form).plain := fun e=>by simpa [Vplain] using (hplain e).2
    have hA:=Vcheck ha
    have hB:=Vcheck (checkedGoal ht')
    let aK:=V t.form⇒.out
    let tctx:=PoolMark.val s aK::PoolMark.val i (V a)::target
    have hv : (IR.var s aK).checkedCore false m n base tctx :=
      checkedFreshVar s (arrowOut hB hpb)
    have hrel : ∀ e∈(.val i a::ctx),e.VMap∈tctx :=
      mapRelWeaken (mapRelExtend rel) (fun _ e=>List.mem_cons_of_mem _ e)
    have hport : base=false→PoolMark.port∈tctx :=
      fun e=>List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (port e))
    obtain ⟨hc,cf⟩:=ih (s+1) ht' hv rfl hrel hport
    let w:=(cps t (.var s aK)).run (s+1)
    have wf : w.1.form=.out := cf
    have hb : (IR.lam s aK w.1).checkedCore false m n base (.val i (V a)::target) :=
      checkedLam (arrowOut hB hpb) hc (fun e=>by simp [aK,Form.plain,hpb e,wf])
    have hbody : (.lam s aK w.1 : IR).form=C (V t.form) := by simp only [IR.form,wf,aK,C]
    have hv' : (IR.lam i (V a) (.lam s aK w.1)).checkedCore false m n base target :=
      checkedLam hA hb (fun e=>⟨hpa e,by rw [hbody,Cplain]; exact hpb e⟩)
    apply callOut hk hv'
    rw [hkf]
    change Form.arr (Form.arr (V a) (C (V t.form))) .out =
      Form.arr (Form.arr (V a) (Form.arr aK w.1.form)) .out
    rw [wf]
    rfl
  | app f x ihf ihx =>
    rw [cpsAppRun]; dsimp only
    obtain ⟨_,hf,hx,he⟩:=ht.2
    have hplain : base=true→x.form.plain ∧ (IR.app f x).form.plain := by
      have hf':=checkedGoal hf
      rw [he] at hf'
      exact fromArrowPlain hf'
    let uf:=V f.form
    let va:=V x.form
    let result:=V (IR.app f x).form
    let ctx1:=PoolMark.val s uf::target
    let ctx2:=PoolMark.val (s+1) va::ctx1
    have huForm : uf=.arr va (C result) := by simp [uf,he,V,va,result]
    have pu : base=true→uf.plain := by
      intro e; rw [huForm]
      simp [Form.plain,Cplain,va,result,Vplain,(hplain e).1,(hplain e).2]
    have pv : base=true→va.plain := fun e=>by simpa [va,Vplain] using (hplain e).1
    have hU : (IR.var s uf).checkedCore false m n base ctx2 :=
      checkedCons (checkedFreshVar s (Vcheck (checkedGoal hf))) _
    have hV : (IR.var (s+1) va).checkedCore false m n base ctx2 :=
      checkedFreshVar (s+1) (Vcheck (checkedGoal hx))
    have hUV : (.app (.var s uf) (.var (s+1) va) : IR).checkedCore false m n base ctx2 :=
      checkedApp hU hV huForm
    have hUVForm : (.app (.var s uf) (.var (s+1) va) : IR).form=C result := applyForm huForm
    have hK := checkedCons (checkedCons hk (PoolMark.val s uf)) (PoolMark.val (s+1) va)
    obtain ⟨hBody,bodyForm⟩ := callOut hUV hK (by rw [hUVForm,hkf]; rfl)
    let h':=IR.lam (s+1) va (((.var s uf)@@(.var (s+1) va))@@k)
    have h'Checked : h'.checkedCore false m n base ctx1 :=
      checkedLam (Vcheck (checkedGoal hx)) hBody (fun e=>⟨pv e,by rw [bodyForm]; rfl⟩)
    have h'Form : h'.form=.arr va .out := by change Form.arr va (((.var s uf)@@(.var (s+1) va))@@k).form = _; rw [bodyForm]
    obtain ⟨hxC,hxF⟩:=ihx (s+2) hx h'Checked h'Form
      (mapRelWeaken rel (fun _ h=>List.mem_cons_of_mem _ h))
      (fun e=>List.mem_cons_of_mem _ (port e))
    let w:=(cps x h').run (s+2)
    have wf : w.1.form=.out := hxF
    let hF:=IR.lam s uf w.1
    have hFC : hF.checkedCore false m n base target :=
      checkedLam (Vcheck (checkedGoal hf)) hxC (fun e=>⟨pu e,by rw [wf]; rfl⟩)
    have hFF : hF.form=.arr uf .out := by simp only [hF,IR.form,wf]
    exact ihf w.2 hf hFC hFF rel port
  | gen stored t ih =>
    rw [cpsGenRun]; dsimp only
    obtain ⟨hb,ht'⟩:=ht.2
    subst base
    have hscope : t.form.fits 1 := by
      cases stored with
      | false=>exact ht.1.1
      | true=>exact ((Bool.and_eq_true _ _).mp ht.1.1).1
    have hplain : stored=true→t.form.plain := by
      intro e; subst stored
      exact (Bool.and_eq_true _ _).mp ht.1.1 |>.2
    have hlevel : stored=false→t.form.level+1≤m := by
      intro e; subst stored; exact ht.1.2.1
    let aK:=V t.form⇒.out
    let tctx:=target.map (if stored then PoolMark.freeze else PoolMark.raise)
    have hp : stored=true→(V t.form).plain := fun e=>by simpa [Vplain] using hplain e
    have ha:=arrowOut (Vcheck (checkedGoal ht')) hp
    have hv : (IR.var s aK).checkedCore false m (n+1) stored (.val s aK::tctx) :=
      checkedFreshVar s ha
    have hrel : ∀ e∈ctx.map (if stored then PoolMark.freeze else PoolMark.raise),
        e.VMap∈(.val s aK::tctx) :=
      mapRelWeaken (mapRelGen rel) (fun _ e=>List.mem_cons_of_mem _ e)
    have hport : stored=false→PoolMark.port∈(.val s aK::tctx) := by
      intro e; subst stored
      exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨.port,port rfl,rfl⟩)
    obtain ⟨hc,cf⟩:=ih (s+1) ht' hv rfl hrel hport
    let w:=(cps t (.var s aK)).run (s+1)
    have wf : w.1.form=.out := cf
    let b:=IR.lam s aK w.1
    have hB : b.checkedCore false m (n+1) stored tctx :=
      checkedLam ha hc (fun e=>by simp [aK,Form.plain,hp e,wf])
    have hBF : b.form=C (V t.form) := by simp only [b,IR.form,wf,aK,C]
    have hG : (IR.gen stored b).checkedCore false m n false target :=
      checkedGen hB (by rw [hBF,Cfit,Vfit]; exact hscope)
        (fun e=>by rw [hBF,Clevel,Vlevel]; exact hlevel e)
        (fun e=>by rw [hBF,Cplain,Vplain]; exact hplain e)
    apply callOut hk hG
    rw [hkf]
    cases stored <;> simp [IR.form,V,hBF]
  | spec t a ih =>
    obtain ⟨_,ha,ht',⟨b,eb⟩,hm⟩:=ht.2
    by_cases varCase : ∃ i f, t=.var i f
    · obtain ⟨i,f,rfl⟩:=varCase
      change (.spec (.var i (V f)) (V a)@@k).checkedCore false m n base target ∧
        (.spec (.var i (V f)) (V a)@@k).form=.out
      exact checkedOpenCall (checkedMapVar ht' rel) rfl hk hkf ha eb hm
    · have hb : base=false := by
        cases eh : base with
        | false=>rfl
        | true=>
          rw [eh] at hm
          have hf : t.form.flat ∧ a.plain := by simpa using hm
          exact False.elim (varCase (flatLookup (eh ▸ ht') hf.1))
      subst base
      rw [cpsSpecRun a k s (fun i f e=>varCase ⟨i,f,e⟩)]
      let uf:=V t.form
      have hv : (IR.var s uf).checkedCore false m n false (.val s uf::target) :=
        checkedFreshVar s (Vcheck (checkedGoal ht'))
      have hK := checkedCons hk (PoolMark.val s uf)
      obtain ⟨hc,cf⟩:=checkedOpenCall hv rfl hK hkf ha eb hm
      let k':=IR.lam s uf ((.spec (.var s uf) (V a))@@k)
      have hk' : k'.checkedCore false m n false target :=
        checkedLam (Vcheck (checkedGoal ht')) hc (by simp)
      have hk'F : k'.form=.arr uf .out := by change Form.arr uf ((.spec (.var s uf) (V a))@@k).form = _; rw [cf]
      exact ih (s+1) ht' hk' hk'F rel port
  | draw =>
    obtain ⟨_,hb⟩:=ht.2
    subst base
    rw [cpsDrawRun]; dsimp only
    let w:=(convert (.var s N)).run (s+1)
    obtain ⟨hc,cf⟩:=convertChecked (i:=s) (s:=s+1) (ctx:=.val s N::target) (m:=m) (n:=n) (by simp)
    have hK:=checkedCons hk (PoolMark.val s N)
    obtain ⟨hB,hBF⟩:=callOut hK hc (by rw [hkf,cf]; rfl)
    have hN : GoalValid m n false N := ⟨rfl,Nat.zero_le _,rfl⟩
    have hf : (IR.lam s N (k@@w.1)).checkedCore false m n false target :=
      checkedLam hN hB (by simp)
    exact ⟨checkedPort hf (by change Form.arr N (k@@w.1).form=.arr N .out; exact congrArg (Form.arr N) hBF) (port rfl),rfl⟩
  | port | endMark=>exact False.elim (by have hh:=ht.2.1; contradiction)
  | num | recur | prim=>exact False.elim ht.2

theorem cpsSeedChecked {m : Nat} {t : IR}
    (ht : t.checkedCore true m 0 false [.port]) (s : Nat) :
    ((cpsSeed t).run s).1.checkedCore false m 0 false [.port] ∧
    ((cpsSeed t).run s).1.form=.out := by
  have hv := Vcheck (checkedGoal ht)
  let k:=IR.lam s (V t.form) .endMark
  have hk : k.checkedCore false m 0 false [.port] :=
    checkedLam hv (checkedEnd (by simp)) (by simp)
  have hf : k.form=.arr (V t.form) .out := rfl
  exact cpsChecked (s+1) ht hk hf (by intro e he; simp at he; subst e; simp [PoolMark.VMap]) (by simp)

#print axioms cpsChecked
#print axioms cpsSeedChecked

end ParameterFreeReaders.PhysicalPlacement
