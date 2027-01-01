import ParameterFreeReadersPhysical.FactorCompleteness
import ParameterFreeReadersPhysical.ModeInference
namespace ParameterFreeReaders.PhysicalPlacement
open Aperture.Graded.Port Aperture.Graded.ParametricRealize
open Aperture.Tier.Factor
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000

/-- Mode tree of a grade-zero structural adapter, independent of
ordinary context names, the query port, and the instantiated type. -/
def shapeMode : Form→ModeProg 0
  | .out | .slot _=>.lam (.var 0)
  | .arr u v=>.lam (.lam (.feed (shapeMode v) (.feed (.var 1) (.feed (shapeMode u) (.var 0)))))
  | .closed b | .fold b=>.lam (.gen (.feed (shapeMode b) (.replay (.var 0))))

theorem adapterModeAt {q : Plan} {b a : Form}
    (hb : b.fits 1) (e : q.goal=.arr (Form.plug a b) (Form.plug a b)) :
    (adapter b a).modeAt q=shapeMode b := by
  induction b generalizing q a with
  | out | slot =>
    simp [adapter,FactorPlan.modeAt,e,shapeMode]
  | arr x y ix iy=>
    simp only [adapter,FactorPlan.modeAt,e,Form.plug,shapeMode,Plan.childBind,Option.getD_some,Plan.lambda,Plan.child]
    rw [ix ((Bool.and_eq_true _ _).mp hb).1 rfl,iy ((Bool.and_eq_true _ _).mp hb).2 rfl]
  | closed b ih=>
    simp only [adapter,FactorPlan.modeAt,e,Form.plug,shapeMode,Plan.childBind,Option.getD_some,Plan.lambda,Plan.child,Plan.enter]
    exact congrArg (fun t=>ModeProg.lam (.gen (.feed t (.replay (.var 0))))) (ih (a:=.slot 0) hb (by change Form.arr b b=Form.arr (Form.plug (.slot 0) b) (Form.plug (.slot 0) b); rw [Form.plugSelf (b:=b) hb]))
  | fold b ih=>
    simp only [adapter,FactorPlan.modeAt,e,Form.plug,shapeMode,Plan.childBind,Option.getD_some,Plan.lambda,Plan.child,Plan.store]
    exact congrArg (fun t=>ModeProg.lam (.gen (.feed t (.replay (.var 0))))) (ih (a:=.slot 0) ((Bool.and_eq_true _ _).mp hb).1 (by simp [Form.plugSelf ((Bool.and_eq_true _ _).mp hb).1]))

/-- In grade zero, the old typed factor adapter has literally the
same mode tree. Proof irrelevance removes all color certificates. -/
theorem adaptMode (down : Aperture.Tier.Ty→Aperture.Tier.Ty→Maps)
    (plug : Aperture.Tier.Ty→Aperture.Tier.Ty→Aperture.Tier.Ty)
    (c : Nat) (a : Aperture.Tier.Ty) (b : Form) (u : Bool) (r : Nat→Nat) (outside : Nat)
    (h : (adapt 0 down plug c a b.view u).color≤0) :
    modeErase r outside (adapt 0 down plug c a b.view u) h=shapeMode b := by
  induction b generalizing c a u r outside with
  | out | slot => rfl
  | arr x y ix iy=>
    let p:=adapt 0 down plug c a x.view (!u)
    let v:=adapt 0 down plug c a y.view u
    have hh : max p.color v.color≤0 := by
      change (Aperture.Tier.Factor.arrMap p v).color≤0 at h
      rwa [arrColor] at h
    have hx: p.color≤0 := (Nat.max_le.mp hh).1
    have hy: v.color≤0 := (Nat.max_le.mp hh).2
    let r2:=Aperture.Pure.liftRen (Aperture.Pure.liftRen r)
    change ModeProg.lam (.lam (.feed (modeErase ((r2∘Nat.succ)∘Nat.succ) (outside+1+1) v hy)
      (.feed (.var 1) (.feed (modeErase ((r2∘Nat.succ)∘Nat.succ) (outside+1+1) p hx) (.var 0))))) = _
    rw [show modeErase ((r2∘Nat.succ)∘Nat.succ) (outside+1+1) v hy=shapeMode y from iy _ _ _ _ _ _,
        show modeErase ((r2∘Nat.succ)∘Nat.succ) (outside+1+1) p hx=shapeMode x from ix _ _ _ _ _ _]
    rfl
  | closed b ih | fold b ih=>
    all_goals
      let p:=adapt 0 down plug (Aperture.Tier.raised 0 c 0) (Aperture.Tier.operand 0 0 a) b.view u
      have hh : p.color≤0 := by
        change (Aperture.Tier.Factor.allMap 0 p).color≤0 at h
        rwa [allColor] at h
      let r1:=Aperture.Pure.liftRen r
      change ModeProg.lam (.gen (.feed (modeErase (r1∘Nat.succ) (outside+1) p hh) (.replay (.var 0)))) = _
      rw [show modeErase (r1∘Nat.succ) (outside+1) p hh=shapeMode b from ih _ _ _ _ _ _]
      rfl

theorem kappaMode (a b : Form) (u : Bool) (r : Nat→Nat) (outside : Nat)
    (h : (kappa 0 a.view b.view u).color≤0) :
    modeErase r outside (kappa 0 a.view b.view u) h=shapeMode b :=
  adaptMode _ _ _ _ b u r outside h

#print axioms adapterModeAt
#print axioms kappaMode

open Aperture.Tier
open Aperture.Tier.Factor (P kappa mark)
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
/-- Exact local lookup agreement for the ordinary typing context and the
physical marked context. This records indices, not just existence of a
matching entry. Type opening retains dead physical slots. -/
def IR.modeCoherent (names : List Nat) (ctx : List PoolMark) : IR→Prop
  | .var i a=>∀ j, findMark (.val i a) ctx=some j→findName i names=some j
  | .lam i a t=>t.modeCoherent (i::names) (.val i a::ctx)
  | .app f x=>f.modeCoherent names ctx ∧ x.modeCoherent names ctx
  | .gen s t=>t.modeCoherent names (ctx.map (if s then PoolMark.freeze else PoolMark.raise))
  | .spec t _=>t.modeCoherent names ctx
  | .port t=>t.modeCoherent names ctx ∧ ∀ j, findMark .port ctx=some j→j=names.length
  | .endMark=>∀ j, findMark .port ctx=some j→j=names.length
  | _=>False

theorem liftId : Aperture.Pure.liftRen id=id := by funext i; cases i <;> rfl

theorem viewBody {f b : Form} (he : f.body=some b) : f.view=.all 0 b.view := by
  cases f <;> first | cases he; rfl | contradiction

theorem modeGoal (t : FactorPlan) {q r : Plan} (hg : q.goal=r.goal) :
    t.modeAt q=t.modeAt r := by
  induction t generalizing q r with
  | pick=>rfl
  | bind t ih=>
    cases eq : q.goal <;>
      simp only [FactorPlan.modeAt,Plan.childBind,eq,←hg,Option.getD_some,Option.getD_none] <;>
      congr 1 <;> exact ih (by first | rfl | exact hg)
  | feed a f v ih ik=>
    simp only [FactorPlan.modeAt]
    rw [ih (q:=q.child (.arr a q.goal)) (r:=r.child (.arr a r.goal)) (by simp [Plan.child,hg]),ik (q:=q.child a) (r:=r.child a) rfl]
  | «seal» f a t ih=>
    simp only [FactorPlan.modeAt]
    exact congrArg (fun z=>ModeProg.seal z (f.body.getD .out).wire) (ih (q:=q.child f) (r:=r.child f) rfl)
  | replay f t ih=>
    simp only [FactorPlan.modeAt]
    exact congrArg _ (ih (q:=q.child f) (r:=r.child f) rfl)

/-- The actual factor mode tree is the ordinary typed factor erasure
whenever the exact name lookups agree. This theorem simultaneously
identifies the inferred type and proves color zero, including all
Seal adapters and type opening/replay. -/
theorem modeCorrespondence {m : Nat} {ir : IR} {ctx : List PoolMark} {q : Plan} {names : List Nat}
    {Γ : List Aperture.Tier.Ty} {t : FactorPlan} {a : Aperture.Tier.Ty} {p : P}
    (hg : q.goal=ir.form)
    (hc : ir.checkedCore false m q.depth q.base ctx)
    (hm : ir.modeCoherent names ctx)
    (hf : factor ctx ir=some t)
    (hi : inferFactor names Γ ir=some (a,p)) :
    a=ir.form.view ∧ ∃ h : p.color≤0, modeErase id names.length p h=t.modeAt q := by
  induction ir generalizing ctx q names Γ t a p with
  | var i b =>
    obtain ⟨j,hj⟩:=hc.2
    have hn:=hm j hj
    simp [factor,hj] at hf; subst t
    simp only [inferFactor,hn,Option.bind,bind] at hi
    split at hi
    · cases hi
      exact ⟨rfl,Nat.le_refl _,rfl⟩
    · contradiction
  | lam i b ir ih =>
    simp only [factor] at hf
    cases hft : factor (.val i b::ctx) ir with
    | none=>simp [hft] at hf
    | some t0=>
      simp [hft] at hf; subst t
      simp only [inferFactor] at hi
      cases hit : inferFactor (i::names) (b.view::Γ) ir with
      | none=>simp [hit] at hi
      | some z=>
        obtain ⟨a0,p0⟩:=z
        simp [hit] at hi
        obtain ⟨rfl,rfl⟩:=hi
        have he : q.goal=.arr b ir.form := hg
        obtain ⟨ha0,hcolor,he0⟩:=ih (q:=q.lambda b ir.form) rfl hc.2.2.2 hm hft hit
        refine ⟨by simp [IR.form,Form.view,ha0],hcolor,?_⟩
        change ModeProg.lam (modeErase (Aperture.Pure.liftRen id) (names.length+1) p0 hcolor)=_
        rw [liftId]
        simp only [FactorPlan.modeAt,Plan.childBind,he,Option.getD_some]
        congr 1
  | app f x ihf ihx =>
    cases eF : factor ctx f with
    | none=>simp [factor,eF] at hf
    | some tf=>
      cases eX : factor ctx x with
      | none=>simp [factor,eF,eX] at hf
      | some tx=>
        simp [factor,eF,eX] at hf; subst t
        cases iF : inferFactor names Γ f with
        | none=>simp [inferFactor,iF] at hi
        | some vF=>
          obtain ⟨aF,pF⟩:=vF
          have he : f.form=.arr x.form (IR.app f x).form := hc.2.2.2.2
          obtain ⟨hfTy,hfCol,hfMode⟩:=ihf (q:=q.child (.arr x.form q.goal))
            (by rw [hg,he]; rfl) hc.2.2.1 hm.1 eF iF
          rw [he,Form.view] at hfTy
          subst aF
          cases iX : inferFactor names Γ x with
          | none=>simp [inferFactor,iF,iX] at hi
          | some vX=>
            obtain ⟨aX,pX⟩:=vX
            obtain ⟨hxTy,hxCol,hxMode⟩:=ihx (q:=q.child x.form) rfl hc.2.2.2.1 hm.2 eX iX
            subst aX
            simp [inferFactor,iF,iX] at hi
            obtain ⟨rfl,rfl⟩:=hi
            refine ⟨rfl,Nat.max_le.mpr ⟨hfCol,hxCol⟩,?_⟩
            change ModeProg.feed (modeErase id names.length pF hfCol) (modeErase id names.length pX hxCol)=_
            rw [hfMode,hxMode]; rfl
  | gen s ir ih =>
    let ctx':=ctx.map (if s then PoolMark.freeze else PoolMark.raise)
    cases eF : factor ctx' ir with
    | none=>simp [factor,ctx',eF] at hf
    | some tf=>
      have ef' : factor (ctx.map (if s then PoolMark.freeze else PoolMark.raise)) ir=some tf := eF
      simp [factor,ef'] at hf; subst t
      cases iF : inferFactor names (Γ.map (rename (bump 0))) ir with
      | none=>simp [inferFactor,iF] at hi
      | some v=>
        obtain ⟨a0,p0⟩:=v
        simp [inferFactor,iF] at hi
        obtain ⟨rfl,rfl⟩:=hi
        cases s with
        | false=>
          have e : q.goal=.closed ir.form := hg
          obtain ⟨ha0,hcol,hmode⟩:=ih (q:=q.enter ir.form) rfl hc.2.2 hm eF iF
          refine ⟨by simp [IR.form,Form.view,ha0],hcol,?_⟩
          change ModeProg.gen (modeErase id names.length p0 hcol)=_
          rw [hmode]
          simp [FactorPlan.modeAt,Plan.childBind,e]
        | true=>
          have e : q.goal=.fold ir.form := hg
          obtain ⟨ha0,hcol,hmode⟩:=ih (q:=q.store ir.form) rfl hc.2.2 hm eF iF
          refine ⟨by simp [IR.form,Form.view,ha0],hcol,?_⟩
          change ModeProg.gen (modeErase id names.length p0 hcol)=_
          rw [hmode]
          simp [FactorPlan.modeAt,Plan.childBind,e]
  | spec ir b ih =>
    obtain ⟨_,hb,hT,⟨body,eb⟩,mask⟩:=hc.2
    have hBody:=bodyBounds (checkedGoal hT) eb
    have Eq : q.goal=Form.plug b body := by simp [hg,IR.form,eb]
    cases eF : factor ctx ir with
    | none=>simp [factor,eF,eb] at hf
    | some tf=>
      simp [factor,eF,eb] at hf; subst t
      cases iF : inferFactor names Γ ir with
      | none=>simp [inferFactor,iF] at hi
      | some v=>
        obtain ⟨a0,p0⟩:=v
        obtain ⟨ha0,hcol,hmode⟩:=ih (q:=q.child ir.form) rfl hT hm eF iF
        rw [viewBody eb] at ha0
        subst a0
        simp [inferFactor,iF] at hi
        obtain ⟨rfl,rfl⟩:=hi
        have hpK : (kappa 0 b.view body.view false).color≤0 := Aperture.Tier.Factor.kappaColor 0 _ _ false
        have hpSeal : (P.seal p0 (mark 0 0 body.view)).color≤0 :=
          Nat.max_le.mpr ⟨hcol,Aperture.Tier.Factor.markColor _ _ _⟩
        refine ⟨?_,Nat.max_le.mpr ⟨hpK,hpSeal⟩,?_⟩
        · have filled:=(Form.filled hBody.1 hb.1).2.2
          simpa [IR.form,eb] using filled.symm
        · change ModeProg.feed (modeErase id names.length (kappa 0 b.view body.view false) hpK)
            (.seal (modeErase id names.length p0 hcol) body.wire)=_
          rw [kappaMode,hmode]
          simp only [FactorPlan.modeAt,eb,Option.getD_some]
          -- All child plans retain the same goal/pool; the seal's extra
          -- feed layer changes only finite fuel.
          have hA : (adapter body b).modeAt (q.child (.arr (Form.plug b body) q.goal))=shapeMode body := by
            apply adapterModeAt hBody.1
            change Form.arr (Form.plug b body) q.goal = Form.arr (Form.plug b body) (Form.plug b body)
            rw [Eq]
          rw [hA]
          congr 2
          exact modeGoal tf rfl
  | port ir ih =>
    obtain ⟨_,_,he,hT,⟨j,hj⟩⟩:=hc.2
    cases eF : factor ctx ir with
    | none=>simp [factor,eF,hj] at hf
    | some tf=>
      simp [factor,eF,hj] at hf; subst t
      cases iF : inferFactor names Γ ir with
      | none=>simp [inferFactor,iF] at hi
      | some v=>
        obtain ⟨a0,p0⟩:=v
        obtain ⟨ha0,hcol,hmode⟩:=ih (q:=q.child ir.form) rfl hT hm.1 eF iF
        rw [he] at ha0
        subst a0
        simp [inferFactor,iF,Form.view,Form.numeral,Aperture.Tier.N] at hi
        obtain ⟨rfl,rfl⟩:=hi
        refine ⟨rfl,hcol,?_⟩
        change ModeProg.feed (.var names.length) (modeErase id names.length p0 hcol)=_
        rw [hmode,hm.2 j hj]
        rfl
  | endMark =>
    obtain ⟨_,_,⟨j,hj⟩⟩:=hc.2
    simp [factor,hj] at hf; subst t
    cases hi
    exact ⟨rfl,Nat.le_refl _,by change ModeProg.var names.length=ModeProg.var j; rw [hm j hj]⟩
  | draw | num | recur | prim=>contradiction

#print axioms modeGoal
#print axioms modeCorrespondence
end ParameterFreeReaders.PhysicalPlacement
